"""Counts the classes of orthogonal Latin hypercubes with two columns, by brute force.

For n runs it goes through all n! orders of the second column against the sorted first column,
keeps the orthogonal ones, and counts the classes under negating a column and exchanging the
two columns (reordering the runs is free, because a design is stored as a set of points).

Usage: python3 classes2.py [n ...]      (default: 7 8 9; 9 runs take about a minute)

Expected: 23, 125 and 845 classes for 7, 8 and 9 runs (see README.md in this folder).
"""
import itertools
import sys


def classes(n):
    levels = list(range(-(n - 1), n, 2))
    designs = set()
    for p in itertools.permutations(levels):
        if sum(a * b for a, b in zip(levels, p)) == 0:
            designs.add(frozenset(zip(levels, p)))
    moves = [lambda a, b: (-a, b), lambda a, b: (a, -b), lambda a, b: (b, a)]
    rest = set(designs)
    count = 0
    sizes = {}
    while rest:
        start = next(iter(rest))
        orbit = {start}
        stack = [start]
        while stack:
            d = stack.pop()
            for g in moves:
                e = frozenset(g(a, b) for a, b in d)
                if e not in orbit:
                    orbit.add(e)
                    stack.append(e)
        rest -= orbit
        count += 1
        sizes[len(orbit)] = sizes.get(len(orbit), 0) + 1
    return len(designs), count, dict(sorted(sizes.items()))


if __name__ == "__main__":
    for n in [int(a) for a in sys.argv[1:]] or [7, 8, 9]:
        total, count, sizes = classes(n)
        print(f"n = {n}: {total} designs with a sorted first column, {count} classes; "
              f"classes by number of such designs: {sizes}")
