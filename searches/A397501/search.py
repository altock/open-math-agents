"""Find equal subset sums via individual coefficients and alternating prefixes."""
import argparse
from math import comb


def subset_masks(relation, length):
    positive = negative = 0
    for i in range(length):
        digit = relation % 16
        if digit == 15:
            digit = -1
        elif digit not in (0, 1):
            return None
        relation = (relation - digit) // 16
        if digit == 1:
            positive |= 1 << i
        elif digit == -1:
            negative |= 1 << i
    assert relation == 0
    return positive, negative


def triple(relations):
    for i, (positive, negative) in enumerate(relations):
        for p, q in relations[:i]:
            for plus, minus in [(p, q), (q, p)]:
                if not ((positive & minus) or (negative & plus)):
                    base = negative | minus
                    return (base, (base ^ negative) | positive, (base ^ minus) | plus)


def indices(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def search(n, width):
    length = (n + 1) // 2
    values, encodings, positions = [], [], []
    c = 1
    for k in range(length):
        h = c * (n-k) // n
        singleton = 16**k
        prefix = (16 * singleton + (-1)**k) // 17
        for val, enc in [(c, singleton), (h, prefix)]:
            if values and values[-1] == val and encodings[-1] == enc:
                continue
            values.append(val)
            encodings.append(enc)
            positions.append(k)
        c = c * (n-k) // (k+1)

    # Use exact integer keys. A collision must be compared to every
    # algebraically distinct expression at that weight, even if earlier
    # expressions did not give a ternary relation.
    seen = {}
    extras = {}
    relations = set()

    def compare(weight, encoding):
        if weight < 0:
            weight, encoding = -weight, -encoding
        if weight not in seen:
            seen[weight] = encoding
            return
        first = seen[weight]
        if first == encoding or encoding in extras.get(weight, ()):
            return
        for previous in (first, *extras.get(weight, ())):
            diff = abs(encoding - previous)
            if diff:
                pair = subset_masks(diff, length)
                if pair:
                    relations.add(pair)
        extras.setdefault(weight, []).append(encoding)

    compare(0, 0)
    for j, (val, enc) in enumerate(zip(values, encodings)):
        compare(val, enc)
        for i in range(j, -1, -1):
            if positions[j] - positions[i] > width:
                break
            compare(val + values[i], enc + encodings[i])
            compare(val - values[i], enc - encodings[i])
    rels = sorted(relations)
    for positive, negative in rels:
        assert sum(comb(n, i) for i in indices(positive)) == sum(comb(n, i) for i in indices(negative))
    witness = triple(rels)
    if witness:
        assert len(set(witness)) == 3
        assert len({sum(comb(n,i) for i in indices(s)) for s in witness}) == 1
    return rels, witness


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('last', type=int)
    parser.add_argument('width', type=int)
    parser.add_argument('--first', type=int, default=1)
    args = parser.parse_args()
    assert args.first % 2 and args.last % 2 and args.first <= args.last and args.width >= 0
    counts = {}
    for row in range(args.first, args.last + 1, 2):
        relations, found = search(row, args.width)
        counts[len(relations)] = counts.get(len(relations), 0) + 1
        if relations:
            print('row', row, 'relations', [(indices(p), indices(q)) for p,q in relations], flush=True)
        if found:
            print('TRIPLE', row, [indices(s) for s in found], flush=True)
            break
    print('histogram', counts, flush=True)
