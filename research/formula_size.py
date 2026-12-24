"""Exact De Morgan formula sizes of all Boolean functions on at most 3 variables.

A De Morgan formula is a binary tree whose internal nodes are AND or OR and
whose leaves are literals (a variable or its negation). Its size is the
number of leaves. This script finds the minimum size of every nonconstant
function by exhaustive dynamic programming over sizes, keeps an explicit
witness formula for each function, and compares against Khrapchenko's bound.

This is a finite exhaustive computation about tiny functions. The values are
prior art. It says nothing about asymptotic lower bounds, circuits, or P
versus NP.
"""
import argparse
from itertools import combinations

MAX_VARIABLES = 3


def variable_table(n, i):
    """Truth table of x_i as an integer; bit `a` is the value on assignment `a`."""
    return sum(1 << a for a in range(1 << n) if (a >> i) & 1)


def minimal_formulas(n):
    """Return {truth table: (size, witness)} for every nonconstant function.

    Level s is built from every split s = a + (s - a) of two smaller levels,
    so a function first appears at its exact minimum size.
    """
    if not 1 <= n <= MAX_VARIABLES:
        raise ValueError(f"supported variable counts are 1..{MAX_VARIABLES}")
    mask = (1 << (1 << n)) - 1
    best = {}
    levels = {1: []}
    for i in range(n):
        table = variable_table(n, i)
        for value, witness in ((table, ("var", i)), (mask ^ table, ("not", i))):
            best[value] = (1, witness)
            levels[1].append(value)
    target = mask - 1  # all functions except the two constants
    size = 1
    while len(best) < target:
        size += 1
        new = []
        for a in range(1, size // 2 + 1):
            for f in levels[a]:
                for g in levels[size - a]:
                    for value, op in ((f & g, "and"), (f | g, "or")):
                        if value in (0, mask) or value in best:
                            continue
                        best[value] = (size, (op, best[f][1], best[g][1]))
                        new.append(value)
        levels[size] = new  # may be empty: no 2-variable function has size 3
        # Every function has a DNF with at most n * 2^(n-1) leaves.
        assert size <= n << (n - 1), "search passed the DNF upper bound"
    assert len(best) == target
    return best


def evaluate(witness, n):
    """Independently re-evaluate a witness formula to (truth table, leaves)."""
    mask = (1 << (1 << n)) - 1
    kind = witness[0]
    if kind == "var":
        return variable_table(n, witness[1]), 1
    if kind == "not":
        return mask ^ variable_table(n, witness[1]), 1
    left, left_size = evaluate(witness[1], n)
    right, right_size = evaluate(witness[2], n)
    value = left & right if kind == "and" else left | right
    return value, left_size + right_size


def khrapchenko_holds(table, n, size):
    """Check size * |A| * |B| >= |E(A,B)|^2 for all A in f^-1(0), B in f^-1(1).

    E(A,B) is the set of pairs at Hamming distance one. Exact integers only.
    """
    points = range(1 << n)
    zeros = [a for a in points if not (table >> a) & 1]
    ones = [a for a in points if (table >> a) & 1]
    for ka in range(1, len(zeros) + 1):
        for subset_a in combinations(zeros, ka):
            for kb in range(1, len(ones) + 1):
                for subset_b in combinations(ones, kb):
                    edges = sum(1 for a in subset_a for b in subset_b
                                if bin(a ^ b).count("1") == 1)
                    if size * ka * kb < edges * edges:
                        return False
    return True


def render(witness):
    kind = witness[0]
    if kind == "var":
        return f"x{witness[1]}"
    if kind == "not":
        return f"~x{witness[1]}"
    symbol = " & " if kind == "and" else " | "
    return "(" + render(witness[1]) + symbol + render(witness[2]) + ")"


def report(n):
    best = minimal_formulas(n)
    mask = (1 << (1 << n)) - 1
    histogram = {}
    for table, (size, witness) in best.items():
        value, leaves = evaluate(witness, n)
        assert value == table and leaves == size, "witness does not match"
        assert best[mask ^ table][0] == size, "negation changed the size"
        assert khrapchenko_holds(table, n, size), "Khrapchenko bound violated"
        histogram[size] = histogram.get(size, 0) + 1
    parity = 0
    for i in range(n):
        parity ^= variable_table(n, i)
    lines = [f"variables: {n}",
             f"nonconstant functions: {len(best)}",
             "minimum De Morgan formula size: number of functions"]
    lines += [f"  {size}: {histogram[size]}" for size in sorted(histogram)]
    lines += [f"largest minimum size: {max(histogram)}",
              f"parity of all {n} variables: size {best[parity][0]}",
              f"  witness: {render(best[parity][1])}",
              "PASS: every witness re-evaluates to its function with the stated "
              "size; sizes are invariant under negation; Khrapchenko's bound holds."]
    return lines


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--variables", type=int, default=MAX_VARIABLES)
    for line in report(parser.parse_args().variables):
        print(line)
