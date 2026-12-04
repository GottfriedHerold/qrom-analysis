#!/usr/bin/env python3
"""Coverage rates, bound shapes and matching attacks for leanSPHINCS variants.

The FORS coverage rate of a key that has signed N uniformly indexed messages, in units of
2^-128 (PR 760's `rhoCov`, `Quantum/Sphincs/Coverage.lean`: the mean price of N uniform views):

    rho(N; h, k, a) = 2^128 * E_{m ~ Bin(N, 2^-h)} [ (1 - (1 - 2^-a)^m)^k ]

(2^h FORS instances, k trees of height a). For a pruned key (sphincs.art, kept subtree of 2^b
leaves) the forger's digest must land in the subtree too: rho = 2^128 * 2^(b-h) * E_{m ~ Bin(N, 2^-b)}.

Everything else (the shapes of the proved bounds, the attack costs) is arithmetic on the
constants documented in ANALYSIS.md. Run: python3 analysis/variants.py
"""
import math
from dataclasses import dataclass

LN2 = math.log(2)


def log2_add(x, y):
    big, little = max(x, y), min(x, y)
    if big == -math.inf or big > little + 64:
        return big
    return big + math.log2(1 + 2.0 ** (little - big))


def log2_rho(N, h, k, a, b=None):
    """log2 of rho(N; h, k, a) with kept subtree height b (b = h: full key). Exact binomial."""
    if b is None:
        b = h
    p = 2.0 ** -b
    log_p, log_1mp = -b * LN2, math.log1p(-p)
    log_miss = math.log1p(-(2.0 ** -a))
    total = -math.inf
    log_binom = 0.0
    m = 1
    while m <= N:
        log_binom += math.log(N - m + 1) - math.log(m)
        log_hit = log_binom + m * log_p + (N - m) * log_1mp
        log_cover = k * math.log(-math.expm1(m * log_miss))
        term = (log_hit + log_cover) / LN2
        total = log2_add(total, term)
        if m > N * p and term < total - 60:
            break
        m += 1
    return total + 128 + (b - h)


def rho(N, h, k, a, b=None):
    return 2.0 ** log2_rho(N, h, k, a, b)


def cover_lifetime(h, k, a, b=None, target=2.0):
    """Largest N with rho(N) <= target (target 2: the classical cover attack reaches 2^-127)."""
    lo, hi = 1, 1
    while rho(hi, h, k, a, b) <= target:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if rho(mid, h, k, a, b) <= target:
            lo = mid
        else:
            hi = mid
    return lo


# ---------------------------------------------------------------------------------------------
# The shapes of the bounds, in amplitude units of 2^-64 (PR 760 and this repository).

def qrpm_depth_coeff(rho_, lo_bits):
    """The coefficient a of sqrt(q * min(d, q)) in the direct QRPM proof with the Half event:
    4.9 (h rounds) + sqrt(24 * 2^lo * rho) (coverage) + 39 (hybrid)."""
    return 4.899 + math.sqrt(24 * 2.0 ** lo_bits * rho_) + 39


def qrom_depth_coeff(rho_):
    """The coefficient of sqrt(q * min(d, q)) in the QROM proof: sqrt(6 (1 + rho)) + 2."""
    return math.sqrt(6 * (1 + rho_)) + 2


def bits_qrpm(q, d, rho_, lo_bits, sqrt_coeff=642.0, const=57 * 2.0 ** 30):
    """-log2 of ((a sqrt(q d') + 642 sqrt q + 231 q^(7/4)/2^99 + 57 2^30)/2^64)^2 at this variant's
    coverage term."""
    dp = min(d, q)
    a = qrpm_depth_coeff(rho_, lo_bits)
    amp = (a * math.sqrt(q * dp) + sqrt_coeff * math.sqrt(q) + 231 * q ** 1.75 / 2.0 ** 99 + const) / 2.0 ** 64
    return -2 * math.log2(amp)


def bits_qrom(q, d, rho_):
    dp = min(d, q)
    a = qrom_depth_coeff(rho_)
    amp = (a * math.sqrt(q * dp) + q / 2.0 ** 55 + 257.3 * math.sqrt(q) + 1.818 * 2.0 ** 32) / 2.0 ** 64
    return -2 * math.log2(amp)


def bits_attack_cover(q, d, rho_):
    """Grover over (R, m) for a covered digest: P processors for D rounds, q = P D, succeed with
    probability about P * D^2 * rho 2^-128 = q min(d, q) rho 2^-128 (capped at 1)."""
    p = min(1.0, q * min(d, q) * rho_ / 2.0 ** 128)
    return -math.log2(p)


def bits_attack_hash(q, d, n_bits=128):
    """Grover for a preimage / second preimage of one addressed n-bit hash value: q min(d,q) 2^-n."""
    p = min(1.0, q * min(d, q) / 2.0 ** n_bits)
    return -math.log2(p)


# ---------------------------------------------------------------------------------------------
# The variants of sphincs.art (leanSPHINCS.tex, "The scheme"): lifetime, shape, FTS.

@dataclass
class Variant:
    name: str
    lifetime_log2: int
    h: int          # index bits
    layers: tuple   # layer heights, bottom first ((h,) for a pruned one-tree key)
    k: int
    a: int
    N: int          # the paper's proved lifetime (FORS column), or the cover lifetime


def digest_layout(h, h0, k, a):
    """FIPS 205 Algorithm 19 as leanVM reads it: md bytes, tree-index bytes, leaf bytes; then
    the index bits in call 1 of a two-call digest (bytes 32..), the Half event's loss 2^lo."""
    md = -(-(k * a) // 8)
    tree_bits = h - h0
    tree_bytes = -(-tree_bits // 8)
    leaf_bytes = -(-h0 // 8)
    total = md + tree_bytes + leaf_bytes
    calls = -(-total // 32)
    # index bits held by call 0: the tree-index bytes below position 32 (cut to tree_bits,
    # big endian) and the leaf bytes below 32.
    bits_call0 = 0
    for pos in range(md, total):
        if pos >= 32:
            break
        if pos < md + tree_bytes:
            j = pos - md                                  # big-endian byte j of the tree index
            top = tree_bits - 8 * (tree_bytes - 1 - j)    # bits of this byte that survive the cut
            bits_call0 += min(8, max(0, top))
        else:
            j = pos - md - tree_bytes
            top = h0 - 8 * (leaf_bytes - 1 - j)
            bits_call0 += min(8, max(0, top))
    lo = h - bits_call0 if calls > 1 else 0
    return md, tree_bytes, leaf_bytes, total, calls, lo


VARIANTS = [
    Variant("leanVM leanSPHINCS (2^30, layered 8+8+10, FORS 24x10)", 30, 26, (8, 8, 10), 24, 10, 1182000000),
    Variant("2^24 layered 7+7+10, FORS 19x9", 24, 24, (7, 7, 10), 19, 9, 16700000),
    Variant("2^26 layered 7+7+10, FORS 23x9", 26, 24, (7, 7, 10), 23, 9, 73300000),
    Variant("2^28 layered 7+7+10, FORS 24x10", 28, 24, (7, 7, 10), 24, 10, 293000000),
    Variant("2^32 layered 9+9+10, FORS 24x10", 32, 28, (9, 9, 10), 24, 10, 4730000000),
    Variant("2^24 one tree h=20, FORS 24x10", 24, 20, (20,), 24, 10, 17600000),
    Variant("2^26 one tree h=22, FORS 24x10", 26, 22, (22,), 24, 10, 72200000),
    Variant("2^28 one tree h=24, FORS 24x10", 28, 24, (24,), 24, 10, 293000000),
    Variant("2^30 one tree h=26, FORS 24x10", 30, 26, (26,), 24, 10, 1180000000),
    Variant("2^32 one tree h=28, FORS 24x10", 32, 28, (28,), 24, 10, 4730000000),
]


def main():
    print("# Calibration: rho at leanVM's parameters (PR 760 certifies 1.4726)")
    r = rho(1182000000, 26, 24, 10)
    print(f"rho(1182000000; 26, 24, 10) = {r:.5f}")
    print()

    print("# The coverage rate against the lifetime, leanVM's layout (h = 26, k = 24, a = 10)")
    print("| N (signatures) | rho | coverage attack, sequential q to reach 1/2 | QRPM a | QROM a |")
    print("|---|---|---|---|---|")
    for e in [20, 22, 24, 26, 27, 28, 29, 30, 30.14, 31, 32]:
        N = int(2 ** e)
        r = rho(N, 26, 24, 10)
        qhalf = math.sqrt(2.0 ** 127 / r)  # q^2 rho 2^-128 = 1/2
        print(f"| 2^{e:g} | {r:.4g} | 2^{math.log2(qhalf):.1f} | {qrpm_depth_coeff(r, 16):.0f} | {qrom_depth_coeff(r):.2f} |")
    print()

    print("# sphincs.art variants: digest layout, coverage rate at the proved lifetime, bound coefficients")
    print("| variant | h | digest bytes / calls | lo bits (2^lo loss) | rho at N | cover lifetime (rho<=2) | QRPM a | QROM a |")
    print("|---|---|---|---|---|---|---|---|")
    for v in VARIANTS:
        h0 = v.layers[0]
        md, tb, lb, tot, calls, lo = digest_layout(v.h, h0, v.k, v.a)
        r = rho(v.N, v.h, v.k, v.a)
        cl = cover_lifetime(v.h, v.k, v.a)
        print(f"| {v.name} | {v.h} | {tot} / {calls} | {lo} | {r:.3g} | {cl:.3g} | {qrpm_depth_coeff(r, lo):.0f} | {qrom_depth_coeff(r):.2f} |")
    print()

    print("# Sequential crossover (log2 of the least q with the bound, or the attack, at 1/2), leanVM layout, by lifetime")
    print("| N | QRPM bound | QRPM, one-call digest (lo = 0) | QROM bound | cover attack | hash Grover | QRPM bound at q=2^64, d=1 (bits) | QROM at q=2^64, d=1 |")
    print("|---|---|---|---|---|---|---|---|")
    for e in [20, 24, 26, 28, 29, 30, 30.14, 31]:
        N = int(2 ** e)
        r = rho(N, 26, 24, 10)
        print(f"| 2^{e:g} | 2^{crossover(lambda q: bits_qrpm(q, q, r, 16)):.1f} | 2^{crossover(lambda q: bits_qrpm(q, q, r, 0)):.1f} | 2^{crossover(lambda q: bits_qrom(q, q, r)):.1f} | 2^{crossover(lambda q: bits_attack_cover(q, q, r)):.1f} | 2^{crossover(lambda q: bits_attack_hash(q, q)):.1f} | {bits_qrpm(2.0**64, 1, r, 16):.1f} | {bits_qrom(2.0**64, 1, r):.1f} |")
    print()

    print("# Pruned keys (sphincs.art): kept subtree b, h = 24, FORS 24x10: cover lifetime")
    print("| b | cover lifetime (rho <= 2) | paper's cover figure |")
    print("|---|---|---|")
    paper = {24: "3.59e8 (forest)", 20: "2.63e7 (forest)", 14: "5.18e5 (forest)", 8: "1.00e4 (forest)"}
    for b in [24, 20, 14, 8]:
        print(f"| {b} | {cover_lifetime(24, 24, 10, b):.3g} | {paper[b]} |")
    print()

    print("# Multi-user (QROM, PR 760's certified rhoMaxR): the worst-covered user and the matching attack")
    print("| users n | rhoMax (certified) | QROM a = sqrt(6(1+rhoMax)) + 2 | bound crossover (sequential) | cover attack on the worst user, crossover |")
    print("|---|---|---|---|---|")
    for n, rm in [(1, 1.4726), (2 ** 10, 2.31), (2 ** 20, 10.95), (2 ** 32, 116.4), (2 ** 40, 483.3), (2 ** 48, 1791), (2 ** 56, 6059), (2 ** 64, 17861)]:
        print(f"| 2^{math.log2(n):.0f} | {rm} | {qrom_depth_coeff(rm):.2f} | 2^{crossover(lambda q: bits_qrom_mu(q, rm, n)):.1f} | 2^{crossover(lambda q: bits_attack_cover(q, q, rm)):.1f} |")
    print()

    print("# Hash output length n (digest, PK.seed, randomizer n bits; Keccak-f and its capacity unchanged):")
    print("# the proof's hash-target terms scale as 2^-n/2 per amplitude unit, the coverage term does not.")
    print("# Sequential crossover of the shape ((43.9 sqrt(q d') + 641 sqrt q + ...) 2^-n/2 + 1522 sqrt(q d') 2^-64)^2, and of the attacks.")
    print("| n | lifetime | QRPM bound (2^16 loss) | QRPM bound, one-call digest | QROM-shape bound | cover attack | hash Grover |")
    print("|---|---|---|---|---|---|---|")
    for n in [128, 160, 192, 256]:
        for e in [30.14, 28, 24]:
            N = int(2 ** e)
            r = rho(N, 26, 24, 10)
            print(f"| {n} | 2^{e:g} | 2^{crossover(lambda q: bits_qrpm_n(q, r, 16, n)):.1f} | 2^{crossover(lambda q: bits_qrpm_n(q, r, 0, n)):.1f} | 2^{crossover(lambda q: bits_qrom_n(q, r, n)):.1f} | 2^{crossover(lambda q: bits_attack_cover(q, q, r)):.1f} | 2^{crossover(lambda q: bits_attack_hash(q, q, n)):.1f} |")


def crossover(bits_fn, lo=0.0, hi=200.0):
    """log2 of the least q with bits_fn(q) <= 1 (probability 1/2), by bisection on log2 q."""
    if bits_fn(2.0 ** lo) <= 1:
        return lo
    for _ in range(60):
        mid = (lo + hi) / 2
        if bits_fn(2.0 ** mid) <= 1:
            hi = mid
        else:
            lo = mid
    return hi


def bits_qrom_mu(q, rho_, n):
    r = math.sqrt(1 + rho_)
    amp = ((math.sqrt(6) * r + 2) * q + 257.3 * math.sqrt(q) + 909 * r + 30) / 2.0 ** 64
    p = 0.51 * n ** 2 / 2.0 ** 128 + amp ** 2
    return -math.log2(p)


def bits_qrpm_n(q, rho_, lo_bits, n):
    """The direct QRPM shape with every hash-target term at 2^-n/2 and the coverage term at 2^-64
    (sequential, q^(7/4) term dropped: it is a Keccak capacity term, below 2^-25 q here)."""
    hash_amp = (43.9 * q + 641 * math.sqrt(q) + 57 * 2.0 ** 30) * 2.0 ** (-n / 2)
    cov_amp = math.sqrt(24 * 2.0 ** lo_bits * rho_) * q * 2.0 ** -64
    return -2 * math.log2(hash_amp + cov_amp)


def bits_qrom_n(q, rho_, n):
    hash_amp = (2 * q + 257.3 * math.sqrt(q) + 1.818 * 2.0 ** 32) * 2.0 ** (-n / 2)
    cov_amp = math.sqrt(6 * (2.0 ** (-n) * 2.0 ** 128 + rho_)) * q * 2.0 ** -64
    return -2 * math.log2(hash_amp + cov_amp)



if __name__ == "__main__":
    main()
