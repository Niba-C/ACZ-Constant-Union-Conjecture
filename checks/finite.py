#!/usr/bin/env python3
"""Enumerate all ordered optimum pairs and compare them to the paper.
Python 3.10+, standard library only. Never run with -O. No theorem-based pruning.
A set is an n-bit integer. A family is a bit vector indexed by sets.
"""
import csv, hashlib, itertools, math, sys


def bits(z):
    while z:
        a = z & -z
        yield a
        z -= a


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & mask


def family(ss):
    f = 0
    for s in ss:
        f |= 1 << s
    return f


def solve(n, ell, direct=False):
    vertices = range(1 << n)
    allsets = (1 << len(vertices)) - 1
    rows = [family(b for b in vertices if (a & b).bit_count() == ell)
            for a in vertices]
    # A single left set with its right neighbours gives an actual lower bound.
    lower = max(map(int.bit_count, rows))
    cutoff = 1 + math.isqrt(lower - 1)
    if direct:
        # Completely independent of the intersection-closure pruning.
        if n > 4:
            raise ValueError("direct enumeration restricted to n <= 4")
        candidates = range(1, allsets + 1)
    else:
        # One side of any optimum is a common neighbourhood of size >= cutoff.
        # Start with the vacuous intersection, including all possible vertices.
        candidates = {allsets}
        for row in sorted(set(rows), key=int.bit_count):
            if row.bit_count() >= cutoff:
                extra = {c & row for c in candidates if (c & row).bit_count() >= cutoff}
                candidates.update(extra)
    winners, best = set(), 0
    for left in candidates:
        right = allsets
        for b in bits(left):
            right &= rows[b.bit_length()-1]
            if not right:
                break
        prod = left.bit_count() * right.bit_count()
        if prod > best:
            winners.clear()
            best = prod
        if prod == best and prod:
            winners.add((left, right))
            if not direct:
                winners.add((right, left))
    if best < lower:
        raise RuntimeError((n, ell, best, lower))
    return best, winners, len(candidates), lower, cutoff


def matchings(m):
    if not m:
        yield ()
        return
    a = m & -m
    for b in bits(m ^ a):
        for rest in matchings(m ^ a ^ b):
            yield (a | b,) + rest


def model(n, ell):
    top = (1 << n) - 1
    if not ell:
        for x in subsets(top):
            yield family(subsets(x)), family(subsets(top ^ x))
        return
    if n < 2 * ell - 1:
        a = 1 << top
        b = family(s for s in subsets(top) if s.bit_count() == ell)
        yield a, b
        yield b, a
        return
    for k in (2*ell-1, 2*ell):
        for t in range(min(k, n-k) + 1):
            for core in itertools.combinations(bits(top), k+t):
                free = top ^ sum(core)
                for double in itertools.combinations(core, 2*t):
                    single = sum(core) ^ sum(double)
                    for pairs in matchings(sum(double)):
                        blocks = pairs + tuple(bits(single))
                        a0 = [single]
                        for pair in pairs:
                            a0 = [s | i for s in a0 for i in bits(pair)]
                        b0 = [sum(j) for j in itertools.combinations(blocks, ell)]
                        for x in subsets(free):
                            a = family(s | f for s in a0 for f in subsets(x))
                            b = family(s | f for s in b0 for f in subsets(x ^ free))
                            yield a, b
                            yield b, a


def main():
    w = csv.writer(sys.stdout, lineterminator="\n")
    w.writerow('n ell delta row_lower cutoff candidates maximum piecewise ACZ ordered_pairs model_pairs missing extra direct_left_families sorted_pairs_sha256'.split())
    for n in range(9):
        for ell in range(n+1):
            best, actual, cnt, lower, cutoff = solve(n, ell)
            exp = set(model(n, ell))
            direct = ''
            if n <= 4:
                b, pairs, direct, _, _ = solve(n, ell, direct=True)
                if b != best or pairs != actual:
                    raise RuntimeError(('direct', n, ell))
            d = n - ell
            acz = max((1 << m)*math.comb(n-m, d-m) for m in range(d+1))
            value = (math.comb(2*ell, ell) << (n-2*ell) if n >= 2*ell
                     else math.comb(n, ell))
            h = hashlib.sha256()
            width = ((1 << n) + 7) // 8
            for a, b in sorted(actual):
                h.update(a.to_bytes(width, 'little'))
                h.update(b.to_bytes(width, 'little'))
            w.writerow((n, ell, d, lower, cutoff, cnt, best, value, acz, len(actual),
                        len(exp), len(actual-exp), len(exp-actual), direct, h.hexdigest()))
            sys.stdout.flush()
            if actual != exp or not (best == value == acz):
                raise RuntimeError(('mismatch', n, ell))


if __name__ == '__main__':
    main()
