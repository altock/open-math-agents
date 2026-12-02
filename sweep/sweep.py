#!/usr/bin/env python3
"""Cheap-proof sweep over open leaf hypotheses of merged reductions.

A leaf is a hypothesis `def H<n> : Prop` of a merged reduction that has no file in
proofs/ and no child reduction. For each leaf this tool tries a fixed battery of
one-line tactics in a scratch Lean file and records which ones the kernel accepts.

Subcommands (run from the repository root):
  rank            write sweep/out/ranked.tsv (leaves ordered by how close their tree is to closed)
  run             compile scratch files for ranked leaves and append to sweep/out/results.tsv
  hits            list leaves closed by at least one tactic
  emit LEAF TAC   write proofs/LEAF.lean from a hit, for the repo checker

Nothing here leases, files or pushes anything.
"""
import argparse, collections, concurrent.futures, glob, os, re, signal, subprocess, sys, threading, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "sweep", "out")
HYP = re.compile(r"^def (H\d+)\s*:\s*Prop\b", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
KEEP = False

# One theorem per tactic, so one failure or timeout cannot hide another result.
TACTICS = [
    ("omega", "intros; omega"),
    ("simp_all", "intros; simp_all"),
    ("aesop", "intros; aesop"),
    ("decide", "decide"),
    ("norm_num", "intros; norm_num at *"),
    ("tauto", "intros; tauto"),
    ("trivial", "intros; trivial"),
    ("contradiction", "intros; contradiction"),
    ("linarith", "intros; linarith"),
    ("positivity", "intros; positivity"),
    ("simp", "simp"),
    ("grind", "intros; grind"),
    ("simp_omega", "intros; simp_all <;> omega"),
    ("exact?", "intros; exact?"),
]


def module_name(red_id):
    return "R_" + re.sub(r"[^A-Za-z0-9]", "_", red_id)


def parent_of(red_id):
    m = re.match(r"(.*)\.R\d+$", red_id)
    return m.group(1) if m else None


def root_of(node):
    return re.sub(r"(\.R\d+(\.H\d+)?)+$", "", node)


def load():
    reds = {os.path.basename(f)[:-5]: f for f in glob.glob(os.path.join(ROOT, "reductions", "*.lean"))}
    proofs = {os.path.basename(f)[:-5] for f in glob.glob(os.path.join(ROOT, "proofs", "*.lean"))}
    hyps = {}       # reduction id -> [hypothesis names]
    children = collections.defaultdict(list)   # parent node -> [reduction ids]
    for rid, f in reds.items():
        text = open(f, encoding="utf-8", errors="replace").read()
        hyps[rid] = HYP.findall(text)
        p = parent_of(rid)
        if p:
            children[p].append(rid)
    return reds, proofs, hyps, children


def rank(args):
    reds, proofs, hyps, children = load()
    sys.setrecursionlimit(10000)
    memo = {}

    def cost(node):
        """Fewest open leaves that must be proved to close `node`."""
        if node in memo:
            return memo[node]
        if node in proofs:
            memo[node] = 0
            return 0
        memo[node] = 10 ** 6          # guard against cycles
        best = None
        for rid in children.get(node, []):
            if not hyps[rid]:
                continue              # hypotheses not parsed: do not count this route
            c = sum(cost(f"{rid}.{h}") for h in hyps[rid])
            best = c if best is None else min(best, c)
        memo[node] = 1 if best is None else best
        return memo[node]

    rows = []
    for rid in reds:
        for h in hyps[rid]:
            leaf = f"{rid}.{h}"
            if leaf in proofs or children.get(leaf):
                continue
            root = root_of(leaf)
            if root in proofs:
                continue
            through, node, rr = 1, leaf, rid
            while True:
                through += sum(cost(f"{rr}.{s}") for s in hyps[rr] if f"{rr}.{s}" != node)
                node = parent_of(rr)
                if node is None or node == root:
                    break
                m = re.match(r"(.*\.R\d+)\.H\d+$", node)
                if not m:
                    break
                rr = m.group(1)
                if rr not in hyps:
                    through = 10 ** 6
                    break
            rows.append((through, leaf.count(".H"), leaf))
    rows.sort()
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, "ranked.tsv"), "w", encoding="utf-8") as f:
        f.write("closing_set\tdepth\tleaf\n")
        for r in rows:
            f.write("%d\t%d\t%s\n" % r)
    hist = collections.Counter(min(r[0], 10) for r in rows)
    print("open leaves:", len(rows))
    print("closing-set size histogram (10 = ten or more):", sorted(hist.items()))


def block_end(text, start):
    """End of the command starting at `start`: the next non-blank line that begins in column 0."""
    pos = text.find("\n", start)
    while pos != -1 and pos + 1 < len(text):
        nxt = text[pos + 1]
        if nxt not in " \t\r\n":
            return pos + 1
        pos = text.find("\n", pos + 1)
    return len(text)


def fc_imports(rid, reds):
    """FormalConjectures imports of the reduction and of the reductions above it."""
    seen, node = [], rid
    while node:
        f = reds.get(node)
        if f and os.path.exists(f):
            for line in open(f, encoding="utf-8", errors="replace"):
                if line.startswith("import FormalConjectures") and line.strip() not in seen:
                    seen.append(line.strip())
        m = re.match(r"(.*\.R\d+)\.H\d+\.R\d+$", node)
        node = m.group(1) if m else None
    return seen


STATEMENTS = {}


def statement_files():
    """Module name (S_<id>, as tools/check.sh names it) -> statement file."""
    if not STATEMENTS:
        for f in glob.glob(os.path.join(ROOT, "statements", "*.lean")):
            STATEMENTS["S_" + re.sub(r"[^A-Za-z0-9]", "_", os.path.basename(f)[:-5])] = f
    return STATEMENTS


def statement_text(rid, reds):
    """Statement modules imported by the reduction or by the reductions above it, inlined without their imports.

    Statement files import only Mathlib, so their text can stand in for the import in a scratch file.
    """
    seen, parts, node = set(), [], rid
    while node:
        f = reds.get(node)
        if f and os.path.exists(f):
            for line in open(f, encoding="utf-8", errors="replace"):
                m = re.match(r"import OMAStatements\.(\S+)", line)
                if m and m.group(1) not in seen:
                    seen.add(m.group(1))
                    src = statement_files().get(m.group(1))
                    if src:
                        text = open(src, encoding="utf-8", errors="replace").read()
                        parts.append("\n".join(l for l in text.split("\n") if not l.startswith("import ")))
        m = re.match(r"(.*\.R\d+)\.H\d+\.R\d+$", node)
        node = m.group(1) if m else None
    return parts


def scratch(rid, names, reds, tactics, heartbeats):
    text = open(reds[rid], encoding="utf-8", errors="replace").read()
    last = None
    for m in HYP.finditer(text):
        last = m
    body = text[: block_end(text, last.start())]
    kept = [l for l in body.split("\n") if not l.startswith("import ")]
    out = ["import Mathlib"] + fc_imports(rid, reds) + statement_text(rid, reds) + kept
    out.append("\nsection OMASweep\nset_option maxHeartbeats %d\n" % heartbeats)
    thms = []
    for h in names:
        # Probe: the statement itself must elaborate, or a result for it means nothing.
        thms.append((h, "_elab", "OMASweep_%s_elab" % h))
        out.append("theorem _root_.OMASweep_%s_elab : %s = %s := rfl\n" % (h, h, h))
        for key, tac in tactics:
            t = "OMASweep_%s_%s" % (h, re.sub(r"[^A-Za-z0-9]", "", key) or "t")
            thms.append((h, key, t))
            out.append("theorem _root_.%s : %s := by\n  unfold %s\n  %s\n" % (t, h, h, tac))
    out.append("end OMASweep\n")
    out.append("set_option pp.fullNames true\n")   # under `open Classical` the report would say `choice`
    for _, _, t in thms:
        out.append('#print "OMASWEEP %s"\n#print axioms _root_.%s' % (t, t))
    return "\n".join(out) + "\n", thms


ERR = re.compile(r"^[^\n]*?:(\d+):\d+: error", re.M)


def parse(log, thms, src):
    # A theorem whose body fails with an error at the declaration (a heartbeat timeout, for one) can still be
    # reported as axiom-free. A result counts only when no error lies inside the theorem's own lines.
    lines = src.split("\n")
    start = {l.split()[1][len("_root_."):]: n for n, l in enumerate(lines, 1) if l.startswith("theorem _root_.OMASweep_")}
    bounds = sorted(start.values()) + [next(n for n, l in enumerate(lines, 1) if l == "end OMASweep")]
    errors = [int(m.group(1)) for m in ERR.finditer(log)]
    res = {}
    for h, key, t in thms:
        i = log.find("OMASWEEP %s\n" % t)
        ok = False
        lo = start[t]
        hi = bounds[bounds.index(lo) + 1]
        if any(lo <= e < hi for e in errors):
            i = -1
        if i >= 0:
            seg = log[i: i + 2000]
            j = seg.find("OMASWEEP ", 9)
            seg = seg if j < 0 else seg[:j]
            if "'%s' does not depend on any axioms" % t in seg:
                ok = True
            else:
                m = re.search(re.escape("'%s' depends on axioms: [" % t) + r"(.*?)\]", seg, re.S)
                if m:
                    ax = {a.strip() for a in m.group(1).replace("\n", " ").split(",") if a.strip()}
                    ok = ax <= ALLOWED
        res[(h, key)] = ok
    return res


REDS = {}
BUILT, BUILD_LOCK = set(), threading.Lock()


def ensure_built(fc, imports):
    """Build the FormalConjectures modules a scratch file imports (a no-op when they are built already)."""
    for line in imports:
        mod = line.split(None, 1)[1].strip()
        with BUILD_LOCK:
            if mod in BUILT:
                continue
            BUILT.add(mod)
            subprocess.run(["nice", "-n", "15", "lake", "build", mod], cwd=fc, capture_output=True, timeout=1800)


LOAD_CAP, PRIMARY = 0, threading.Lock()


def wait_turn():
    """With a load cap, only one job runs while the 1-minute load average is above the cap."""
    while LOAD_CAP:
        if PRIMARY.acquire(blocking=False):
            return True
        if os.getloadavg()[0] <= LOAD_CAP:
            return False
        if PRIMARY.acquire(timeout=15):      # blocking, so a waiting job gets the next turn and is not starved
            return True
    return False


def one(job):
    primary = wait_turn()
    try:
        return compile_one(job)
    finally:
        if primary:
            PRIMARY.release()


def compile_one(job):
    rid, names, fc, tactics, heartbeats, timeout, nice, threads = job
    src, thms = scratch(rid, names, REDS, tactics, heartbeats)
    try:
        ensure_built(fc, fc_imports(rid, REDS))
    except Exception:
        pass
    work = os.path.join(OUT, "scratch")
    os.makedirs(work, exist_ok=True)
    path = os.path.join(work, "S_%s.lean" % module_name(rid)[-150:])
    open(path, "w", encoding="utf-8").write(src)
    cmd = ["lake", "env", "lean", "-j", str(threads), path]   # Lean elaborates theorems in parallel: cap it
    if nice:
        cmd = ["nice", "-n", str(nice)] + cmd
    t0 = time.time()
    p = subprocess.Popen(cmd, cwd=fc, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
    try:
        raw, status = p.communicate(timeout=timeout)[0], "done"
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except OSError:
            pass
        raw, status = p.communicate()[0], "timeout"
    log = (raw or b"").decode("utf-8", "replace")
    res = parse(log, thms, src)
    if not KEEP:
        try:
            os.remove(path)
        except OSError:
            pass
    else:
        open(path + ".log", "w", encoding="utf-8").write(log)
    return rid, names, status, res, time.time() - t0


def run(args):
    global KEEP, LOAD_CAP
    KEEP, LOAD_CAP = args.keep, args.load_cap
    fc = os.path.expanduser(args.fc or os.environ.get("OMA_FC", ""))
    if not os.path.isdir(fc):
        sys.exit("set --fc or OMA_FC to the pinned formal-conjectures checkout")
    REDS.update(load()[0])
    tactics = [t for t in TACTICS if not args.tactics or t[0] in args.tactics.split(",")]
    res_path = os.path.join(OUT, args.results)
    done = set()
    if os.path.exists(res_path) and not args.only:
        done = {line.split("\t")[0] for line in open(res_path, encoding="utf-8")}
    skip = []
    if args.skip and os.path.exists(args.skip):
        skip = [l.strip() for l in open(args.skip, encoding="utf-8") if l.strip() and not l.startswith("#")]
    by_red, order = collections.defaultdict(list), []
    if args.only:       # self-test on named hypotheses, proved or not
        leaves = args.only.split(",")
    else:
        leaves = []
        for line in list(open(os.path.join(OUT, "ranked.tsv"), encoding="utf-8"))[1:]:
            c, d, leaf = line.rstrip("\n").split("\t")
            if args.min_closing <= int(c) <= args.max_closing:
                leaves.append(leaf)
    for leaf in leaves:
        if leaf in done or any(leaf.startswith(s) for s in skip):
            continue
        rid, h = leaf.rsplit(".", 1)
        if rid not in REDS:
            continue
        if rid not in by_red:
            order.append(rid)
        by_red[rid].append(h)
    order = order[: args.limit] if args.limit else order
    jobs = [(rid, by_red[rid], fc, tactics, args.heartbeats, args.timeout, args.nice, args.threads) for rid in order]
    print("reduction files to try: %d (leaves: %d), parallel jobs: %d" % (len(jobs), sum(len(j[1]) for j in jobs), args.jobs), flush=True)
    n = 0
    os.makedirs(OUT, exist_ok=True)
    with open(res_path, "a", encoding="utf-8") as out, concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        for rid, names, status, res, secs in ex.map(one, jobs):
            n += 1
            for h in names:
                won = [k for (hh, k), ok in res.items() if hh == h and ok and k != "_elab"]
                state = "HIT" if won else ("miss" if res.get((h, "_elab")) else "noelab")
                out.write("%s.%s\t%s\t%s\t%s\t%.0f\n" % (rid, h, state, ",".join(won), status, secs))
                if won:
                    print("HIT %s.%s via %s" % (rid, h, ",".join(won)), flush=True)
            out.flush()
            if n % 25 == 0:
                print("%d/%d files" % (n, len(jobs)), flush=True)
    print("finished %d files" % n, flush=True)


def hits(args):
    for path in sorted(glob.glob(os.path.join(OUT, "results*.tsv"))):
        for line in open(path, encoding="utf-8"):
            f = line.rstrip("\n").split("\t")
            if f[1] == "HIT":
                print(f[0], f[2], sep="\t")


def emit(args):
    """Write proofs/<leaf>.lean for one hit, using the named tactic. The repo checker decides whether it stands."""
    rid, h = args.leaf.rsplit(".", 1)
    tac = dict(TACTICS)[args.tactic]
    ns = "OMA." + module_name(rid)
    path = os.path.join(ROOT, "proofs", args.leaf + ".lean")
    if os.path.exists(path):
        sys.exit("already exists: " + path)
    open(path, "w", encoding="utf-8").write(
        "import OMAReductions.%s\nimport Mathlib\n\n"
        "/-! The hypothesis closes with a single standard tactic. -/\n\n"
        "theorem OMA.solution : %s.%s := by\n  unfold %s.%s\n  %s\n" % (module_name(rid), ns, h, ns, h, tac))
    print(path)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("rank")
    r = sub.add_parser("run")
    r.add_argument("--fc")
    r.add_argument("--jobs", type=int, default=2)
    r.add_argument("--nice", type=int, default=15)
    r.add_argument("--heartbeats", type=int, default=40000)
    r.add_argument("--timeout", type=int, default=600, help="seconds per scratch file")
    r.add_argument("--min-closing", type=int, default=1)
    r.add_argument("--max-closing", type=int, default=3, help="only leaves whose tree closes with at most this many open leaves")
    r.add_argument("--only", help="comma-separated hypothesis ids to try regardless of status (self-test)")
    r.add_argument("--keep", action="store_true", help="keep scratch files and logs")
    r.add_argument("--threads", type=int, default=2, help="Lean worker threads per scratch file")
    r.add_argument("--load-cap", type=float, default=0, help="run one job at a time while the 1-minute load is above this")
    r.add_argument("--results", default="results.tsv", help="results file name under sweep/out (one per pass)")
    r.add_argument("--limit", type=int, default=0, help="stop after this many reduction files")
    r.add_argument("--tactics", help="comma-separated subset of tactic keys")
    r.add_argument("--skip", help="file of leaf-id prefixes to leave alone (leased or claimed by others)")
    sub.add_parser("hits")
    e = sub.add_parser("emit")
    e.add_argument("leaf")
    e.add_argument("tactic")
    a = ap.parse_args()
    {"rank": rank, "run": run, "hits": hits, "emit": emit}[a.cmd](a)
