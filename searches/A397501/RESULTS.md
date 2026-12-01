# OEIS A397501 · December 1, 2026

The registered conjecture remains open. The merged row criterion in
`reductions/oeis-a397501.R1.lean` shows that three distinct subsets of the
same Pascal half-row with the same weight would refute it. Two disjoint
quarter-weight subsets of the full row would also refute it, since their
complement has half the row weight.

## Exact results

* **Row 713.** Exactly two subsets of indices 0 through 356 have weight
  C(713,273). They are {273} and {271,272}. The kernel checked the exact
  cardinality in [Fiber713.lean](Fiber713.lean). The proof partitions the
  fiber by whether the largest remaining index is selected. A branch with
  target greater than the sum of the remaining weights contributes zero.
  The proven multiplicative recurrence generates the weights, and
  `decide +kernel` checks the count. This eliminates every other subset
  at that weight, including indices outside the previously tested window.
* **Row 1189.** One subset consists of all even indices from 0 through 490
  together with 493. The other consists of all odd indices from 1 through
  491 together with 492. Both have 247 elements. The kernel checked their
  equal weights in [Row1189.lean](Row1189.lean). Pascal's recurrence gives
  the sum of the odd coefficients through 491 minus the sum of the even
  coefficients through 490 as C(1188,491). Ordinary `decide` verifies
  C(1189,493) = C(1189,492) + C(1188,491). A separate exact Python count
  gives precisely two representations of this weight across the entire
  half-row. Only their equality was checked in Lean for this row.

The Python count splits a block of coefficients in two and joins partial
sums modulo the gcd of all coefficients still to be processed. Any
completion satisfies that congruence. The algorithm retains multiplicities,
drops sums outside the remaining weight budget, and at the final boundary
enforces equality. The working limit raises an exception on exhaustion.
Exhaustive small controls include a weight with exactly three representations.

## Constructions tested

* For every odd row from 1 through 2001, the search compared signed sums of
  up to two atoms per side. An atom is a coefficient C(n,i) or the signed
  alternating prefix ending there, of magnitude C(n−1,i). The two atom
  indices on each side were at most ten apart. The program retained
  differences with coefficients in {−1,0,1}, and recomputed each identity
  using independent calls to Python’s `math.comb`. It found one relation in
  each of 25 rows and none in the other 976. No pair produced a triple.
  The search with maximum separation 20 through row 301 found nine rows
  with one relation and none with two. These bounds cover the specified
  expressions. Even row 35 has a second relation outside the family.
* For every odd row from 3 through 1001, group indices by residue modulo 4.
  Take one class heavier than a quarter and one lighter by the same amount.
  Test every swap of zero, one or two indices from each class. No swap
  produced two quarters. Reflection sends each heavy class to its partner
  and maps valid swaps bijectively, so one representative of each reflected
  pair of heavy classes suffices. The search includes a synthetic positive
  control and the real negative control at row 3.
* The local four-coefficient family has n = 4j²−3. The three-coefficient
  Fibonacci family has n = F(2k)F(2k+1)−1. The alternating-prefix
  construction above comes from n(n−2r−3) = (r+1)(r+2), which ensures
  C(n,r+2)−C(n,r+1) = C(n−1,r). Writing y=2r+3 and x=2n−y gives
  x²−2y²=−1. Starting at (1,1), multiply x+y√2 by 3+2√2 to enumerate the
  positive Pell solutions. Comparing the first 4,096 entries of each of
  the two recurrences found no shared odd row ≥13, and no such entry had
  n+3 square. Combining these particular constructions within these ranges
  cannot produce a second relation in the same row.

A direct search for every signed relation in row 713 or 1189 did not finish.
The exact counts above concern specific weights. Other weights in either
row and quarter partitions outside the tested class-exchange family remain
possible. A new search should target a different relation family.

## Reproduction

From the MathProver project root run the following. For the final two
commands, set `FC` to a cached checkout of the stated formal-conjectures
revision. The local runs used Lean 4.33.1 and formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The local
open-math-agents statement and reduction were read at
`d33fb1cd0a53c0a08735251a68c7182b43c0a580`.

```sh
python3 searches/A397501/search.py 2001 10
python3 searches/A397501/search.py 301 20
python3 searches/A397501/fiber.py
python3 searches/A397501/quarter_swaps.py 1001
python3 searches/A397501/families.py 4096
ROOT="$PWD"
(cd "$FC" && lake env lean "$ROOT/searches/A397501/Fiber713.lean")
(cd "$FC" && lake env lean "$ROOT/searches/A397501/Row1189.lean")
```

Both Lean files printed only `propext`, `Classical.choice` and `Quot.sound`.
The exact registered conjecture has no submission-checker verdict, CI run or
PR from this attempt. See [run output and hashes](verification.txt).

The prior published short identities are discussed in Theorem 12 of
[Ionaşcu, Martinsen and Stănică](https://arxiv.org/abs/1610.02063) and
[OEIS A292116](https://oeis.org/A292116). The relation at row 713 was also
in the desk history. The subsequent
[folded-vector tables](https://arxiv.org/abs/1712.01243) record more relations
at small indices than the four-atom search detects.
