"""Search for two quarter blocks by exchanging up to two elements per residue class."""
import argparse
from itertools import combinations
from math import comb


def small_subsets(indices, weights):
    yield 0, ()
    for i in indices:
        yield weights[i], (i,)
    for i, j in combinations(indices, 2):
        yield weights[i] + weights[j], (i, j)


def exchanges(weights, use_reflection=False):
    n = len(weights) - 1
    total = sum(weights)
    assert total % 4 == 0
    target = total // 4
    classes = [list(range(r, n+1, 4)) for r in range(4)]
    totals = [sum(weights[i] for i in block) for block in classes]
    for a, heavy in enumerate(classes):
        excess = totals[a] - target
        if excess <= 0:
            continue
        if use_reflection and a > (n-a) % 4:
            continue
        for b, light in enumerate(classes):
            if totals[b] != target-excess:
                continue
            options = dict(small_subsets(light, weights))
            for x, remove in small_subsets(heavy, weights):
                give = options.get(x-excess)
                if give is not None:
                    first = set(heavy).difference(remove).union(give)
                    second = set(light).difference(give).union(remove)
                    assert first.isdisjoint(second)
                    assert sum(weights[i] for i in first) == target
                    assert sum(weights[i] for i in second) == target
                    return first, second
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('last', type=int)
    args = parser.parse_args()
    assert args.last >= 3 and args.last % 2
    assert exchanges([3, 1, 3, 1, 1, 1, 3, 3])
    assert exchanges([1, 3, 3, 1]) is None
    print('controls passed', flush=True)
    for n in range(3, args.last+1, 2):
        half = [comb(n, i) for i in range((n+1)//2)]
        weights = half + half[::-1]
        found = exchanges(weights, use_reflection=True)
        if found:
            print('WITNESS', n, *map(sorted,found), flush=True)
            break
    else:
        print(f'no exchange for {(args.last-1)//2} odd rows, 3 through {args.last}', flush=True)
