#!/usr/bin/env python3
"""Independent exact checker using canonical integer line keys.

Unlike the supplied verifier, this groups all point pairs by primitive direction
and Pluecker moment instead of enumerating triples and testing cross products.
"""
import argparse
from itertools import combinations
from math import gcd
from pathlib import Path


Point = tuple[int, int, int]


def cross(a: Point, b: Point) -> Point:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def read_points(path: Path) -> list[Point]:
    points = []
    for number, line in enumerate(path.read_text().splitlines(), 1):
        line = line.partition("#")[0].strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) != 3:
            raise ValueError(f"{path}:{number}: expected exactly three integers")
        points.append(tuple(map(int, parts)))
    return points


def line_key(a: Point, b: Point):
    """A line's canonical primitive direction and moment a cross direction."""
    direction = tuple(y - x for x, y in zip(a, b))
    divisor = gcd(gcd(abs(direction[0]), abs(direction[1])), abs(direction[2]))
    if divisor == 0:
        raise ValueError("duplicate points do not determine a line")
    direction = tuple(x // divisor for x in direction)
    first_nonzero = next(x for x in direction if x)
    if first_nonzero < 0:
        direction = tuple(-x for x in direction)
    moment = cross(a, direction)
    return direction, moment


def audit(n: int, points: list[Point], expected: int | None = None) -> tuple[bool, str]:
    if expected is not None and len(points) != expected:
        return False, f"count {len(points)} != expected {expected}"
    if len(set(points)) != len(points):
        return False, "duplicate point"
    if any(not (0 <= c < n) for p in points for c in p):
        return False, "point outside cube"

    line_points: dict[tuple[Point, Point], set[Point]] = {}
    for a, b in combinations(points, 2):
        line_points.setdefault(line_key(a, b), set()).update((a, b))
    maximum = max(map(len, line_points.values()), default=0)
    clean = maximum <= 2
    return clean, (
        f"n={n}, points={len(points)}, pair_lines={len(line_points)}, "
        f"maximum_points_on_any_line={maximum}"
    )


def selftest(points: list[Point], n: int, expected: int) -> bool:
    good, good_summary = audit(n, points, expected)
    print(f"CLEAN: {good_summary}; accepted={good}")
    if not good:
        return False
    point_set = set(points)
    bad = None
    for a, b in combinations(points, 2):
        difference = tuple(y - x for x, y in zip(a, b))
        divisor = gcd(gcd(abs(difference[0]), abs(difference[1])), abs(difference[2]))
        if divisor > 1:
            step = tuple(x // divisor for x in difference)
            middle = tuple(x + dx for x, dx in zip(a, step))
            if middle not in point_set:
                bad = points + [middle]
                break
    if bad is None:
        print("CORRUPTION: could not construct an interior lattice point")
        return False
    rejected, bad_summary = audit(n, bad)
    print(f"CORRUPTED: {bad_summary}; rejected={not rejected}")
    return not rejected


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--file", required=True, type=Path)
    parser.add_argument("n", type=int)
    parser.add_argument("expected", type=int)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    points = read_points(args.file)
    if args.selftest:
        return 0 if selftest(points, args.n, args.expected) else 1
    valid, summary = audit(args.n, points, args.expected)
    print(f"{summary}; no_three_collinear={valid}")
    return 0 if valid else 1


if __name__ == "__main__":
    raise SystemExit(main())
