# SPDX-FileCopyrightText: 2026 Jonas Whidden
# SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0
"""Exact checks for the fixed-block manuscript's illustrations."""

from fractions import Fraction
from itertools import product


def f(x: int) -> int:
    return x**3 - 3 * x**2 - 30 * x + 24


def df(x: int) -> int:
    return 3 * x**2 - 6 * x - 30


def v2(x: int) -> int:
    assert x
    return (abs(x) & -abs(x)).bit_length() - 1


def matrix_check(p: int, k: int, q: int) -> Fraction:
    d = (k - 1) * q
    matrix = [[Fraction(p) ** (q * (i - j)) for j in range(k)] for i in range(k)]
    square = Fraction(0)
    for i, j in product(range(k), repeat=2):
        value = matrix[i][j]
        correction = -value if i > j else Fraction(0)
        assert (p**d * value).denominator == 1
        assert (correction / p**q).denominator == 1
        assert value == matrix[i][0] * matrix[0][j]
        square += (int(i == j) - value - correction) ** 2
    assert square == sum(
        (k - h) * Fraction(1, p ** (2 * q * h)) for h in range(1, k)
    )
    assert square <= Fraction(k, p ** (2 * q) - 1)
    return square / k


def main() -> None:
    assert [f(x) for x in (-6, -3, 1, 8)] == [-120, 60, -8, 104]
    assert all(x % 3 == 0 for x in (-3, -30, 24)) and 24 % 9 != 0
    for a, value, slope in [(0, 24, -30), (1, -8, -33), (2, -40, -30)]:
        assert (f(a), df(a)) == (value, slope)
        assert v2(value) > 2 * v2(slope)
        assert v2(value) - v2(slope) >= 2
    cases = list(product((2, 3, 5), range(2, 9), range(1, 9)))
    for p, k, q in cases:
        matrix_check(p, k, q)
    assert matrix_check(2, 3, 1) == Fraction(3, 16)
    print(f"Field checks passed; {len(cases)} matrix cases; relative squared error 3/16.")


if __name__ == "__main__":
    main()
