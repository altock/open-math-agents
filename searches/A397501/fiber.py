"""Count every half-row subset of a specified weight, using exact gcd filters."""
import argparse
from bisect import bisect_right
from itertools import accumulate
from math import comb, gcd, log2


def extend(frontier, weights, max_digit=1):
    for w in weights:
        merged = frontier.copy()
        for value, count in frontier.items():
            for d in range(1, max_digit + 1):
                total = value + d*w
                merged[total] = merged.get(total, 0) + count
        frontier = merged
    return frontier


def fiber(weights, target, work_limit=19, max_digit=1):
    assert target >= 0 and max_digit >= 1 and all(w > 0 for w in weights)
    assert weights == sorted(weights)
    weights = weights[:bisect_right(weights, target)]
    suffix_total = list(reversed(list(accumulate(reversed(weights))))) + [0]
    suffix_gcd = list(reversed(list(accumulate(reversed(weights), gcd)))) + [0]
    # A modulus larger than the total sum implements exact equality at the end.
    suffix_gcd[-1] = max_digit*suffix_total[0] + target + 1
    digit_bits = log2(max_digit+1)
    states = {0: 1}
    i = 0
    while i < len(weights) and states:
        size_bits = (len(states) - 1).bit_length()
        width = min(len(weights) - i, int((2 * work_limit - size_bits) / digit_bits))
        if width < 1:
            raise RuntimeError(f'frontier at {i} exceeds the working limit')
        # Pick a boundary where the remaining coefficients share a large gcd.
        # The estimate schedules the exact joins; it never discards a solution.
        j = min(range(i+1, i+width+1), key=lambda j:
                (max(0, size_bits+(j-i)*digit_bits-(suffix_gcd[j]//suffix_gcd[i]).bit_length()+1), -j))
        cut = i + max(0, int((j - i - size_bits/digit_bits) / 2))
        left = extend(states, weights[i:cut], max_digit)
        right = extend({0: 1}, weights[cut:j], max_digit)
        modulus = suffix_gcd[j]
        buckets = {}
        for value, count in right.items():
            buckets.setdefault(value % modulus, []).append((value, count))
        next_states = {}
        for value, count in left.items():
            for other, multiplicity in buckets.get((target-value) % modulus, ()):
                new = value + other
                if 0 <= target-new <= max_digit*suffix_total[j]:
                    next_states[new] = next_states.get(new, 0) + count * multiplicity
                    if len(next_states) > 2**work_limit:
                        raise RuntimeError(f"more than {2**work_limit} states after index {j-1}")
        states, i = next_states, j
    return states.get(target, 0)


def weights_for(n):
    return [comb(n, i) for i in range((n+1)//2)]


def controls():
    for weights in ([1, 2, 3, 4, 5], weights_for(13)):
        counts = extend({0: 1}, weights)
        for target in sorted({0, 1, 7, 9, 10, max(counts), max(counts)+1, *counts}):
            assert fiber(weights, target, 8) == counts.get(target, 0)
    assert fiber([1, 2, 3, 4, 5], 5) == 3
    print('controls passed', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--bits', type=int, default=19)
    args = parser.parse_args()
    controls()
    for n, indices in [(13, [3, 6]), (35, [*range(0, 13, 2), 15]), (103, [40]),
                       (713, [273]), (1189, [*range(0, 491, 2), 493])]:
        weights = weights_for(n)
        target = sum(weights[i] for i in indices)
        print(n, 'representations', fiber(weights, target, args.bits), flush=True)
