#!/usr/bin/env python3
"""Exact replay of the channel, decoder, and least-witness construction.

Infinite fixtures have integer-indexed omega blocks. The scaffold is
represented by its membership rule, not a truncated list.
"""
from dataclasses import dataclass
from itertools import combinations, product

Point = tuple[int, int]
Mask = frozenset[Point]


def powerset(points):
    return [frozenset(items) for n in range(len(points) + 1)
            for items in combinations(points, n)]


def weight(point: Point) -> int:
    b, n = point
    return 1 << (((b + n) * (b + n + 1)) // 2 + b)


def rank(mask: Mask) -> tuple[int, int]:
    # An injective rank into N x N for the finite masks in this replay.
    return len(mask), sum(map(weight, mask))


@dataclass(frozen=True)
class Query:
    # None represents the limit of infinitely many omega blocks.
    blocks: int | None
    data: Mask

    def contains(self, p: Point) -> bool:
        block, off = p
        return p in self.data or (
            block >= 0 and off >= 0 and off % 3 == 2
            and (self.blocks is None or block < self.blocks)
        )

    def decode(self):
        # Read by pointwise membership on each candidate block base.
        bases = {(b, (n // 3) * 3) for b, n in self.data}
        return (frozenset(p for p in bases if self.contains(p)),
                frozenset((b, n) for b, n in bases if self.contains((b, n + 1))))

    def least(self):
        return min(self.data | {(0, 2)})

    def cofinal_tail_at(self, n: int) -> Point:
        if self.blocks is None:  # omega^2
            return (n + 1, 2)
        return (self.blocks - 1, 3 * n + 5)

    def dominating_index(self, p: Point) -> int:
        if self.blocks is None:
            return p[0]
        return p[1] // 3

    def selector_bit(self):
        l, r = self.decode()
        return rank(l) < rank(r)

    def answer_at(self, n: int) -> Point:
        if self.selector_bit():
            return self.least() if n == 0 else self.cofinal_tail_at(n - 1)
        return self.cofinal_tail_at(n)


def query(blocks: int | None, l: Mask, r: Mask) -> Query:
    assert blocks is None or blocks > 0
    assert all(n % 3 == 0 and (blocks is None or b < blocks)
               for b, n in l | r)
    return Query(blocks, l | {(b, n + 1) for b, n in r})


def projection(mask: Mask, color: int) -> Mask:
    return frozenset((b, n - color) for b, n in mask if n % 3 == color)


def compare(blocks, a, b, ta, tb):
    for i in range(3):
        l, r = projection(a, i), projection(b, i)
        if l != r:
            q = query(blocks, l, r)
            return q.answer_at(0) == q.least()
    for x, y in zip(ta, tb, strict=True):
        if x != y:
            return x < y
    return False


def specification(a, tail):
    per_track = [set(), set(), set()]
    for block, off in a:
        q, r = divmod(off, 3)
        per_track[r].add((block, 3 * q))
    return tuple(rank(frozenset(p)) for p in per_track) + (tail,)


def main():
    nqueries = nwitnesses = ncmp = nfibers = nrestrictions = 0
    for blocks in (1, 2, 5, None):
        last = blocks - 1 if blocks is not None else 9
        points = sorted({(0, 0), (0, 3), (last, 0), (last, 12)})
        for l, r in product(powerset(points), repeat=2):
            q = query(blocks, l, r)
            assert q.decode() == (l, r)
            assert q.contains(q.least())
            bit = rank(l) < rank(r)
            first = q.answer_at(0)
            assert (first == q.least()) == bit
            # By its formula, the tail is strictly increasing:
            # either the block increases by 1 or the offset by 3.
            seq = [q.answer_at(n) for n in range(12)]
            assert all(map(q.contains, seq))
            assert seq == sorted(set(seq))
            for block, off in product(range(5) if blocks is None else range(blocks),
                                      (0, 1, 2, 3, 52, 200)):
                x = (block, off)
                j = q.dominating_index(x) + int(bit)
                y = q.answer_at(j)
                assert x <= y and q.contains(y)
                nwitnesses += 1
            # Independently interpret the membership formula at or near
            # finite-block boundaries, before/after extending the ordinal.
            if blocks is not None:
                for terminal in (0, 1, 2, 7):
                    for b, n in product(range(blocks + 1), range(17)):
                        p = (b, n)
                        ambient = b < blocks or (b == blocks and n < terminal)
                        core = ambient and b < blocks
                        i = n % 3
                        expected = core and (i == 2 or
                            (i == 0 and p in l) or
                            (i == 1 and (b, n - 1) in r))
                        assert q.contains(p) == expected
                        nrestrictions += 1
            nqueries += 1

    for blocks in (0, 1, 2, None):
        left = [] if blocks == 0 else [(0, 0), (0, 1), (0, 2), (0, 3)]
        masks = powerset(left)
        cases = list(product(masks, product((False, True), repeat=2)))
        for (a, ta), (b, tb) in product(cases, repeat=2):
            assert compare(blocks, a, b, ta, tb) == (
                specification(a, ta) < specification(b, tb)
            )
            ncmp += 1

    supports = powerset([(0, 0), (0, 1), (0, 2)])
    candidates = [(a, (False,)) for a in supports]
    for family in powerset(candidates):
        selected = [x for x in family if not any(
            compare(1, z[0], x[0], z[1], x[1]) for z in family
        )]
        expected = [min(family, key=lambda x: specification(*x))] if family else []
        assert selected == expected
        nfibers += 1

    # Also allow the relation defining the fiber to call the same selector.
    for inp in supports:
        family = [(a, t) for a, t in candidates if query(
            1, projection(a, 0), projection(inp, 1)).selector_bit()]
        selected = [x for x in family if not any(
            compare(1, z[0], x[0], z[1], x[1]) for z in family
        )]
        assert selected == ([min(family, key=lambda x: specification(*x))]
                            if family else [])
        nfibers += 1

    print("Limit fixtures: omega, omega*2, omega*5, omega^2")
    print(f"Exact pair-query decodes and readouts: {nqueries}")
    print(f"Exact pointwise cofinality witnesses: {nwitnesses}")
    print(f"Comparisons against independent tuple specification: {ncmp}")
    print(f"Exact ordinal-cut membership checks: {nrestrictions}")
    print(f"Fiber existence and unique-minimum checks: {nfibers}")
    print("PASS")


if __name__ == "__main__":
    main()
