#!/usr/bin/env python3
"""Certificate verifier: 53-C1/C2 (Amini-Seresht--Khaledi--Kochar, J. Appl. Prob. 57 (2020)).
Exact rational arithmetic only (fractions.Fraction). No randomness, no private paths.
Writes data.json (per-item raw data) next to this script and prints a summary.
Negative tests and a positive control are included; any failure raises AssertionError.

Notation matches the manuscript: p=(p_1,...,p_n) is the signature,
h_p(j)=p_j/(p_j+...+p_n), h~_p(j)=p_j/(p_1+...+p_j), and the condition-(9)
resp. (10) sequence is restricted to indices in supp(p)={i: p_i>0}
(terms beyond the support, where the denominator is 0, are excluded).
Enumeration counts (n=4,5) are over *labelled* coherent systems on [n]:
distinct families of minimal path sets are counted separately, so
permuted copies count separately; systems are not identified up to
isomorphism and distinct signatures are not what is counted.  A system
is coherent here if its minimal path sets form a nonempty antichain not
containing the empty set and every component lies in some minimal path
set.  The "prefix" enumeration class is {p_1>0 and p_n=0} (a subclass of
the prefix-supported signatures (p_1,...,p_j,0,...,0), j<n); the
"equal-length" class is the systems all of whose minimal path sets have
the same length.  The search that originally found the n=7 example is
not reproduced; the exhibited system is verified from its path sets.
"""
import json, math, os
from fractions import Fraction
from itertools import combinations, permutations

HERE = os.path.dirname(os.path.abspath(__file__))
data = {}

def fr(x): return f"{x.numerator}/{x.denominator}"

# ---------- C1: parametric family, dual route ----------
# Minimal paths P1=[n]\{3}, P2=[n]\{1,2} (1-based). Claimed signature:
# p=((n-3)/n, (3n-5)/(n(n-1)), 2/(n(n-1)), 0,...,0); cond-(9) seq a_j=(n-j)*h_p(j+1),
# h_p(j)=p_j/(p_j+...+p_n): a=(n-3, (3n-5)/3, n-2), a1-a2=1/3>0 => (9) fails (needs nondecreasing).
c1 = []
for n in range(4, 31):
    p_closed = [Fraction(n-3, n), Fraction(3*n-5, n*(n-1)), Fraction(2, n*(n-1))] + [Fraction(0)]*(n-3)
    assert sum(p_closed) == 1
    if n <= 8:  # route A: full permutation enumeration of failure order
        P1, P2 = set(range(n))-{2}, set(range(n))-{0, 1}
        cnt = [0]*n
        for perm in permutations(range(n)):
            failed = set()
            for k, x in enumerate(perm):
                failed.add(x); alive = set(range(n))-failed
                if not (P1 <= alive or P2 <= alive):
                    cnt[k] += 1; break
        p_perm = [Fraction(c, math.factorial(n)) for c in cnt]
        assert p_perm == p_closed, (n, p_perm, p_closed)
    seq = [(n-j)*p_closed[j]/sum(p_closed[j:]) for j in range(n) if sum(p_closed[j:]) > 0]
    assert seq == [Fraction(n-3), Fraction(3*n-5, 3), Fraction(n-2)], (n, seq)
    assert seq[1]-seq[2] == Fraction(1, 3)
    # dual (suffix) system: reversed signature, cond-(10) seq j*h~_p(j) must be nonincreasing; it is not
    pr = list(reversed(p_closed))
    seq10 = [(j+1)*pr[j]/sum(pr[:j+1]) for j in range(n) if pr[j] > 0]
    assert seq10 == [Fraction(n-2), Fraction(3*n-5, 3), Fraction(n-3)], (n, seq10)
    assert seq10[1]-seq10[0] == Fraction(1, 3)  # strict increase violates nonincreasing
    c1.append({"n": n, "signature": [fr(x) for x in p_closed],
               "cond9_seq": [fr(x) for x in seq], "a1_minus_a2": fr(seq[1]-seq[2]),
               "cond10_dual_seq": [fr(x) for x in seq10],
               "permutation_route": n <= 8})
data["C1"] = c1
print(f"C1: n=4..30 closed form OK; permutation route n=4..8 agrees; a1-a2=1/3 for all n")

# Table 1/2 rows claimed increasing in the paper; exact sequences are not.
tables = []
for sig in [(Fraction(1,4), Fraction(7,12), Fraction(1,6), Fraction(0)),
            (Fraction(2,5), Fraction(1,2), Fraction(1,10), Fraction(0), Fraction(0))]:
    n = len(sig)
    seq = [(n-j)*sig[j]/sum(sig[j:]) for j in range(n) if sum(sig[j:]) > 0]
    assert not all(seq[i] <= seq[i+1] for i in range(len(seq)-1))
    tables.append({"signature": [fr(x) for x in sig], "cond9_seq": [fr(x) for x in seq],
                   "increasing": False})
data["C1_table_rows"] = tables
print(f"C1 tables: seqs {[t['cond9_seq'] for t in tables]} not increasing")

# ---------- Exact enumeration at n=4,5 (labelled systems; see docstring) ----------
def antichains_bruteforce(n):
    subsets = [frozenset(c) for r in range(n+1) for c in combinations(range(n), r)]
    res = []
    def rec(i, chosen):
        if i == len(subsets):
            res.append(tuple(chosen)); return
        rec(i+1, chosen)
        s = subsets[i]
        if all(not (s <= t or t <= s) for t in chosen):
            chosen.append(s); rec(i+1, chosen); chosen.pop()
    rec(0, [])
    return res

def antichains_next(prev, n):
    # Antichains in B_n from antichains in B_{n-1} (new element n-1, 0-based):
    # A = A0 union {b+{n-1}: b in A1} with no a in A0 contained in a b in A1.
    return [A0 + tuple(b | {n-1} for b in A1)
            for A0 in prev for A1 in prev
            if not any(a <= b for a in A0 for b in A1)]

def signature_from_paths(paths, n):
    # a_j = #{working j-subsets}, phi_j = a_j/C(n,j), p_i = phi_{n-i+1}-phi_{n-i}.
    phi = [Fraction(sum(1 for c in combinations(range(n), j)
                         if any(p <= set(c) for p in paths)), math.comb(n, j))
           for j in range(n+1)]
    return tuple(phi[n-i+1] - phi[n-i] for i in range(1, n+1))

def cond9_violates_on_support(p):
    n = len(p)
    seq = [(n-j)*p[j]/sum(p[j:]) for j in range(n) if p[j] > 0]  # j+1 in supp(p)
    return any(seq[i] > seq[i+1] for i in range(len(seq)-1))

enumeration = {}
antichains = {4: antichains_bruteforce(4)}
antichains[5] = antichains_next(antichains[4], 5)
assert len(antichains[4]) == 168 and len(antichains[5]) == 7581  # Dedekind numbers
for n in (4, 5):
    systems = [paths for paths in antichains[n]
               if paths and frozenset() not in paths
               and all(any(i in p for p in paths) for i in range(n))]
    signed = [(paths, signature_from_paths(paths, n)) for paths in systems]
    prefix = [p for _, p in signed if p[0] > 0 and p[-1] == 0]
    equal = [p for paths, p in signed if len({len(q) for q in paths}) == 1]
    enumeration[str(n)] = {
        "labelled_coherent_systems": len(systems),
        "p1_positive_pn_zero": len(prefix),
        "p1_positive_pn_zero_cond9_violations_on_support":
            sum(cond9_violates_on_support(p) for p in prefix),
        "equal_length_minimal_path_sets": len(equal),
        "equal_length_cond9_violations_on_support":
            sum(cond9_violates_on_support(p) for p in equal),
    }
assert enumeration["4"]["p1_positive_pn_zero"] == 27
assert enumeration["4"]["p1_positive_pn_zero_cond9_violations_on_support"] == 12
assert enumeration["5"]["p1_positive_pn_zero"] == 496
assert enumeration["5"]["p1_positive_pn_zero_cond9_violations_on_support"] == 160
assert enumeration["4"]["equal_length_minimal_path_sets"] == 54
assert enumeration["5"]["equal_length_minimal_path_sets"] == 1754
assert enumeration["4"]["equal_length_cond9_violations_on_support"] == 0
assert enumeration["5"]["equal_length_cond9_violations_on_support"] == 0
data["enumeration_n4_n5_labelled"] = enumeration
print(f"Enumeration (labelled): {enumeration}")

# ---------- C2: n=7 two-point certificate ----------
# Psi(u)=sum_i n p_i C(n-1,i-1) (1-u)^(i-1) u^(n-i+1); A=u Psi'/Psi, B=(1-u) Psi'/Psi.
# Thm 2.1(c) needs some v in (0,1): A>0 decreasing on (0,v), B<0 decreasing on (v,1).
def psi_coeffs(p):
    n = len(p); coeff = [Fraction(0)]*(n+2)
    for i, pi in enumerate(p, 1):
        if pi == 0: continue
        c = n*pi*math.comb(n-1, i-1)
        for k in range(i):
            coeff[n-i+1+k] += c*math.comb(i-1, k)*(-1)**k
    while coeff and coeff[-1] == 0: coeff.pop()
    return coeff

def ev(c, u): return sum(x*u**k for k, x in enumerate(c))
def deriv(c): return [k*c[k] for k in range(1, len(c))] or [Fraction(0)]
def mul(a, b):
    r = [Fraction(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def sub(a, b):
    r = [Fraction(0)]*max(len(a), len(b))
    for i, x in enumerate(a): r[i] += x
    for i, y in enumerate(b): r[i] -= y
    return r

# positive control: paper Example 3.3 signature (0,1/3,2/3,0) -> Psi=8u^2-12u^3+4u^4
ctrl = psi_coeffs([Fraction(0), Fraction(1,3), Fraction(2,3), Fraction(0)])
assert ctrl == [Fraction(0), Fraction(0), Fraction(8), Fraction(-12), Fraction(4)], ctrl
data["C2_positive_control"] = {"signature": ["0/1", "1/3", "2/3", "0/1"],
                               "psi_coeffs_u_pow": [fr(x) for x in ctrl]}
print("C2 control: Example 3.3 Psi=8u^2-12u^3+4u^4 reproduced")

# negative test: a signature satisfying the A/B sign pattern at the two test points
# must NOT be certified as a counterexample by the two-point test.
def two_point_certificate(p):
    coeff = psi_coeffs(p); d = deriv(coeff)
    u1, u2 = Fraction(7, 10), Fraction(19, 20)
    A1 = u1*ev(d, u1)/ev(coeff, u1)
    # B' numerator: [(-Psi'+(1-u)Psi'')Psi-(1-u)(Psi')^2]/Psi^2 ; sign = sign of numerator (Psi>0)
    d2 = deriv(d)
    num = sub(mul(sub(d2, [x for x in d]), coeff), mul(d, d))  # placeholder replaced below
    # exact: (-d + d2 - u*d2)*coeff - (1-u)*d^2, as polynomial in u
    def shift(c, s): return [Fraction(0)]*s + c
    def add(a, b): return sub(a, [-x for x in b])
    num = sub(mul(sub(add(d2, [-x for x in d]), shift(d2, 1)), coeff),
              sub(mul(d, d), shift(mul(d, d), 1)))
    return coeff, A1, ev(coeff, u1), ev(coeff, u2), ev(num, u2), num

# The exhibited system: minimal path sets as in Table 1 of the manuscript
# (components labelled 1..7; mask bit i-1 stands for component i).
c2_paths_1based = [{1,2,4}, {1,2,6}, {1,3,4}, {1,4,7}, {2,3,5},
                   {2,3,7}, {2,4,7}, {3,4,5}, {3,4,7}, {3,5,6},
                   {3,5,7}, {3,6,7}, {4,5,6}, {4,6,7}, {5,6,7}]
c2_paths = [frozenset(i-1 for i in p) for p in c2_paths_1based]
assert all(not (p < q) for p in c2_paths for q in c2_paths)  # minimal: antichain
assert all(any(i in p for p in c2_paths) for i in range(7))  # coherent
c2_a = [sum(1 for c in combinations(range(7), j)
            if any(p <= set(c) for p in c2_paths)) for j in range(8)]
assert c2_a == [0, 0, 0, 15, 33, 21, 7, 1], c2_a
c2_signature = signature_from_paths(c2_paths, 7)
assert c2_signature == (Fraction(0), Fraction(0), Fraction(2,35), Fraction(18,35),
                        Fraction(3,7), Fraction(0), Fraction(0)), c2_signature

coeff, A1, psi1, psi2, nb2, nbpoly = two_point_certificate(list(c2_signature))
assert coeff == [Fraction(0), Fraction(0), Fraction(0), Fraction(45), Fraction(-108),
                 Fraction(60), Fraction(24), Fraction(-21)], coeff
assert psi1 == Fraction(6825357, 10000000) and A1 == Fraction(-7003, 2211) and A1 < 0
assert ev(deriv(coeff), Fraction(7, 10)) == Fraction(-3088323, 1000000)
assert psi2 == Fraction(24548361, 1280000000) and psi2 > 0
assert nb2 == Fraction(1233167284377, 4096000000000000) and nb2 > 0
# B'(u) is the numerator above divided by Psi(u)^2 (quotient rule).
bprime2 = nb2 / psi2**2
assert bprime2 == Fraction(420557200, 513792889) and bprime2 > 0
data["C2"] = {"n": 7, "signature": [fr(x) for x in c2_signature],
              "minimal_path_sets_1based": [sorted(p) for p in c2_paths_1based],
              "minimal_path_masks_bit_i_minus_1": sorted(
                  sum(1 << (i-1) for i in p) for p in c2_paths_1based),
              "working_subset_counts_a_j": c2_a,
              "psi_coeffs_u_pow": [fr(x) for x in coeff],
              "psi_at_7_10": fr(psi1), "psiprime_at_7_10": fr(ev(deriv(coeff), Fraction(7, 10))),
              "A_at_7_10": fr(A1),
              "psi_at_19_20": fr(psi2), "Bprime_numerator_at_19_20": fr(nb2),
              "Bprime_at_19_20": fr(bprime2),
              "Bprime_numerator_coeffs": [fr(x) for x in nbpoly]}
print(f"C2: a_j={c2_a}; Psi=45u^3-108u^4+60u^5+24u^6-21u^7; "
      f"A(7/10)={A1}<0; B'(19/20)={bprime2}>0")

# negative test: control signature (0,2/3,1/3,0) is known-good in pilot; two-point test must not fire both signs
_, A1n, _, _, nb2n, _ = two_point_certificate([Fraction(0), Fraction(2,3), Fraction(1,3), Fraction(0)])
assert not (A1n < 0 and nb2n > 0), (A1n, nb2n)
data["C2_negative_test"] = {"signature": ["0/1", "2/3", "1/3", "0/1"],
                            "A_at_7_10": fr(A1n), "Bprime_numerator_at_19_20": fr(nb2n),
                            "certificate_fires": False}
print(f"C2 negative test: A(7/10)={A1n}, B'num(19/20)={nb2n}; certificate correctly does not fire")


# ---------- C2 at n=6: all triples except {1,2,3} ----------
n6_paths=[frozenset(c) for c in combinations(range(6),3) if set(c)!={0,1,2}]
assert len(n6_paths)==19
assert all(not (p<q) for p in n6_paths for q in n6_paths)
assert all(any(i in p for p in n6_paths) for i in range(6))
n6_a=[sum(1 for c in combinations(range(6),j) if any(p<=set(c) for p in n6_paths)) for j in range(7)]
assert n6_a==[0,0,0,19,15,6,1], n6_a
n6_sig=signature_from_paths(n6_paths,6)
assert n6_sig==(Fraction(0),Fraction(0),Fraction(1,20),Fraction(19,20),Fraction(0),Fraction(0)), n6_sig
coeff6,A6,psi6_1,psi6_2,nb6,_=two_point_certificate(list(n6_sig))
assert coeff6==[Fraction(0),Fraction(0),Fraction(0),Fraction(57),Fraction(-168),Fraction(165),Fraction(-54)], coeff6
assert A6==Fraction(-349,96) and psi6_1>0 and psi6_2>0
bprime6=nb6/psi6_2**2
assert bprime6==Fraction(600,361), bprime6
data["C2_n6"]={"signature":[fr(x) for x in n6_sig],"working_subset_counts_a_j":n6_a,
 "psi_coeffs_u_pow":[fr(x) for x in coeff6],"A_at_7_10":fr(A6),"Bprime_at_19_20":fr(bprime6)}
print(f"C2 n=6: a_j={n6_a}; signature={n6_sig}; A(7/10)={A6}<0; B'(19/20)={bprime6}>0")

with open(os.path.join(HERE, "data.json"), "w") as f:
    json.dump(data, f, indent=1, sort_keys=True)
print("WROTE data.json")
print("ALL CHECKS PASS")

# --- Enhanced criterion checks (2026-12-26) ---
from fractions import Fraction as F
from math import comb
# alpha=r p, beta=m(1-p); condition 1/r <= beta/alpha <= m+1
# <=> m/(m+(m+1)r) <= p <= m/(m+1)
for n in range(6,31):
    N=comb(n,3); r=n-3; m=3; p=F(1,N)
    assert p < F(m, m+(m+1)*r), n
    ratio=F(m,1)*(1-p)/(r*p)
    assert ratio==F(3*(N-1),n-3) and ratio>4
assert F(1,20) < F(1,5) <= F(3,4)  # n=6 interval [1/5,3/4]
print("Enhanced criterion: interval and n>=6 family OK; GPT constants corrected")
