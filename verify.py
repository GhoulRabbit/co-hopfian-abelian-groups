"""Finite diagnostics for the constructions in Sections 3, 4 and 7.

The tree test is finite-depth. It makes no inference of well-foundedness
from a finite truncation. All calculations are exact. Python 3.10+.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import gcd
from collections import Counter

def all_maps():
    # F_2^2 with coordinatewise multiplication. Integers encode bit pairs.
    # Two identity coordinates and one sum coordinate form the graph of
    # q0 + psi(q1). All four unital substitution maps are used on both sides.
    endos = [tuple(((a >> i) & 1) | (((a >> j) & 1) << 1)
                   for a in range(4)) for i,j in product(range(2),repeat=2)]
    seen = good = 0
    for psi,theta in product(endos, repeat=2):
        src = [(x,y,x ^ psi[y]) for x,y in product(range(4),repeat=2)]
        dest = {(x,y,x ^ theta[y]) for x,y in product(range(4),repeat=2)}
        for a,b,c in product(range(4),repeat=3):
            maps = all((a & x,b & y,c & z) in dest for x,y,z in src)
            predicted = a == c == theta[b] and all(
                (a & psi[y]) == (a & theta[y]) for y in range(4))
            assert predicted == maps
            good += maps
            seen += 1
    assert seen == 1024
    return seen, good

def grow(h):
    # None denotes the absence of a child. A tree always has a root.
    if h == 0:
        return [frozenset([()])]
    opts = [frozenset()] + grow(h-1)
    return [frozenset([()] + [(0,)+w for w in l] + [(1,)+w for w in r])
            for l,r in product(opts,repeat=2)]

def contract(poly):
    # Sparse monomials are sorted tuples of words. Merge equal monomials
    # after substitution, then erase cancellations before tracking a variable.
    out = Counter()
    for mon,c in poly.items():
        out[tuple(s[:-1] for s in mon)] += c
    return {k:v for k,v in out.items() if v}

def var(poly):
    return {s for m,c in poly.items() if c for s in m}

def trace(T, top, height):
    ps = [top]
    for _ in range(height):
        ps.append(contract(ps[-1]))
    ps.reverse()
    live = [var(p) for p in ps]
    i = next(j for j in range(height+1) if live[j])
    t = min(live[i])
    assert len(t) == i and t in T
    for j in range(i+1,height+1):
        t = min(s for s in live[j] if s[:-1] == t)
        assert len(t) == j and t in T
    assert len(t)==height and all(t[:j] in T for j in range(height+1))
    return i

def all_trees():
    count = zeros = tracking = late = 0
    trees = grow(3)
    assert len(trees) == len(set(trees)) == 676
    for T in trees:
        count += 1
        leaves = sorted(s for s in T if len(s)==3)
        zeros += not leaves
        for a in leaves:
            assert trace(T,{(a,):1},3)==0
            tracking+=1
        for a,b in combinations(leaves,2):
            for d in (1,2):
                i = trace(T,{():1,(a,)*d:1,(b,)*d:-1},3)
                j = next(k+1 for k,(x,y) in enumerate(zip(a,b)) if x!=y)
                assert i == j > 0
                late += 1
    return count, zeros, tracking, late

def primes(n):
    return [p for p in range(2,n+1) if all(p%q for q in range(2,int(p**.5)+1))]

def ev(a,x,p,m):
    if any(v.denominator%p==0 for v in a):
        return 0
    return sum(v.numerator * pow(v.denominator,-1,m) * x**j
               for j,v in enumerate(a)) % m

def lift_tests():
    # The obstruction in the one-block example, in truncations. Include
    # a prime power of exponent 2 and a complementary cyclic summand.
    checks = repaired = 0
    for p in primes(101):
        for e in [1,2]:
            m=p**e
            x=(p//2)*(p%5)  # includes zero evaluations (correct these)
            s=x%m if x%p else 1
            repaired+= int(s!=x%m)
            inv=pow(s,-1,m)
            for a,b in product([Q(0),Q(1,3),Q(-5,2),Q(1)],repeat=2):
                orig = ev([a,b],x,p,m)
                image = ev([Q(0),a,b],x,p,m)
                if s==x%m:
                    assert (s*orig)%m==image
                for v in range(min(p,6)):
                    # (u,v) -> (s*u+p^(e-1)*v,v) fixes the chosen line
                    # as a set. Check inverse on both summands.
                    u=(s*orig+(p**(e-1))*v)%m
                    assert inv*(u-(p**(e-1))*v)%m==orig
                    checks+=1
            assert (s*inv)%m==1
            assert gcd(s,m)==1
    return checks,repaired

def test_regular():
    # Exhaust all scalar maps on C2 x C3 x C5, with ambient inverse rule.
    cases = 0
    for values in product(range(2),range(3),range(5)):
        for p,a in zip((2,3,5),values):
            b=pow(a,-1,p) if a else 0
            g=(b+1-a*b)%p
            assert g*(a+1-a*b)%p==1 and a*g*a%p==a
            assert {a*t%p for t in range(p)}=={a*a*t%p for t in range(p)}
        cases+=1
    return cases

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the tests require assertions")
    print("one-arrow coordinate multipliers (tested, preserved)", *all_maps())
    print("binary trees (total, height below 3, branch tests, delayed detections)",*all_trees())
    print("mixed primary coordinates (inverse checks, nonunits repaired)",*lift_tests())
    print("scalar regularity tests",test_regular())
