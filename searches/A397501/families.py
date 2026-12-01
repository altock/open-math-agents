"""Check intersections of three explicit families of binomial relations."""
from argparse import ArgumentParser
from math import isqrt

moduli = (128, 63, 65, 11, 17, 19)
squares = {m: {i*i % m for i in range(m)} for m in moduli}


def is_square(n):
    return all(n % m in squares[m] for m in moduli) and isqrt(n)**2 == n


def fibonacci_rows(count):
    a, b = 1, 2  # F_2, F_3
    for _ in range(count):
        yield a*b-1
        a, b = a+b, a+2*b


def pell_rows(count):
    x, y = 1, 1
    for _ in range(count):
        yield (x+y)//2
        x, y = 3*x+4*y, 2*x+3*y


def common(first, second):
    a, b = iter(first), iter(second)
    x, y = next(a, None), next(b, None)
    while x is not None and y is not None:
        if x == y:
            yield x
            x, y = next(a, None), next(b, None)
        elif x < y:
            x = next(a, None)
        else:
            y = next(b, None)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('count', type=int)
    count = parser.parse_args().count
    assert list(fibonacci_rows(4)) == [1,14,103,713]
    assert list(pell_rows(5)) == [1,6,35,204,1189]
    assert all(is_square(4*i*i) for i in range(100))
    for label, rows in [('Fibonacci', fibonacci_rows(count)), ('Pell', pell_rows(count))]:
        hits = [n for n in rows if n >= 13 and n % 2 and is_square(n+3)]
        print(label, 'and quadratic', hits)
    hits = [n for n in common(fibonacci_rows(count), pell_rows(count)) if n >= 13 and n%2]
    print('Fibonacci and Pell', hits)
    print('terms per recurrence',count)
