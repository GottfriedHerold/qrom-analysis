"""Regenerate PR 760's multi-user coverage certificate (Quantum.Qrom.Sphincs.Multi.CovMaxTab)
at a given lifetime N. Reproduces the Lean definitions exactly over rationals and emits the
dyadic tables, the parameter sets and the per-user-count bounds."""
from fractions import Fraction as F
from math import comb, factorial, log, ceil
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 2**29
ES = [10, 20, 32, 40, 48, 56, 64]
p = F(1, 2**26)
poisRate = F(N) * (1 + F(1, 2**13)) / 2**26
eps = F(1, 2**13)
chernoffRate = eps**2/2 - F(13, 18)*eps**3 - F(2, 9)*eps**4
LN2UB = F(6931471808, 10**10)

def coverProb(m): return (1 - (1 - F(1, 1024))**m)**24

def dy_up(x, bits=50):
    """(a, k) with a / 2^k >= x, a < 2^bits (k >= 0)."""
    if x == 0: return (0, 0)
    k = 0
    while x * 2**k < 2**(bits-1): k += 1
    while k > 0 and x * 2**k >= 2**bits: k -= 1
    a = ceil(x * 2**k)
    return (a, k)
def dy(e): return F(e[0], 2**e[1])

eHat = dy_up(1 / sum(poisRate**i / factorial(i) for i in range(60)))
fHat = dy_up(1 / sum(comb(N-150, i) * p**i for i in range(60)))
tHat = dy_up(2**128 * comb(N, 150) * p**150 / (1 - F(1, 8)))
etaHat = dy_up(1 / sum((chernoffRate*N)**i / factorial(i) for i in range(40)))
assert dy(etaHat) <= F(1, 2) and poisRate < 22
aTab = [(0, 0)] + [dy_up(coverProb(m) * poisRate**m / factorial(m) / (F(m)**24 / 2**240)) for m in range(1, 100)]
gTab = [dy_up(poisRate**m / factorial(m)) for m in range(101)]
bTab = [dy_up(2**128 * dy(fHat) * comb(N, m) * p**m * coverProb(m)) for m in range(150)]
aT = lambda m: dy(aTab[m]); gT = lambda m: dy(gTab[m]); bT = lambda m: dy(bTab[m])

def expTaylor(t): return sum(t**i / factorial(i) for i in range(8)) + t**8 * 9 / (factorial(8) * 8)
def expUB(a, b): return F(27182818286, 10**10)**(a // b) * expTaylor(F(a % b, 2*b))**2

def kapExpr(lamN, lamE, k0):
    b = 2**lamE * 2**138
    s = sum((expUB(lamN * m**24, b) - 1) * aT(m) for m in range(1, k0+1))
    s += (expUB(lamN * k0**24, b) - 1) * gT(k0+1) / (1 - poisRate / (k0+2))
    return 2**26 * dy(eHat) * s + 2 * dy(etaHat)
def betExpr(k0): return sum(bT(m) for m in range(k0+1, 150)) + dy(tHat)

def piece(lamN, lamE, k0, e, kap=None, bet=None):
    kap = kapExpr(lamN, lamE, k0) if kap is None else kap
    bet = betExpr(k0) if bet is None else bet
    lam = F(lamN, 2**lamE)
    top = e * LN2UB + kap
    if top < 1: return None
    return top / lam + 2**e * bet

best = {}
for e in ES:
    cands = []
    for k0 in range(20, 99):
        bet = betExpr(k0)
        if 2**e * bet > 10**6: continue
        for j in range(-80, 41):           # lam = 2^(j/4), lamE = 20
            lam = 2.0**(j/4)
            lamN = round(lam * 2**20)
            if lamN < 1: continue
            if lamN * k0**24 // (2**20 * 2**138) > 400: break   # e^{s a_k0} astronomically large
            kap = kapExpr(lamN, 20, k0)
            if kap > 10**6: break
            v = piece(lamN, 20, k0, e, kap, bet)
            if v is None or v > 10**9: continue
            cands.append((float(v), k0, lamN, kap, bet))
        # keep the search cheap: stop scanning k0 once the tail is negligible and pieces worsen
    cands.sort()
    best[e] = cands[0]
    print(f"e={e}: rhoMax <= {cands[0][0]:.4g}  (k0={cands[0][1]}, lamN={cands[0][2]}/2^20, kap={float(cands[0][3]):.4g}, bet={float(cands[0][4]):.3g})", file=sys.stderr)

# Emit the Lean pieces
def lean_list(tab, per=5):
    rows = []
    for i in range(0, len(tab), per):
        rows.append("  " + ", ".join(f"({a}, {k})" for a, k in tab[i:i+per]))
    return "[\n" + ",\n".join(rows) + "]"
print(f"-- N = {N}")
print(f"def eHat : ℚ := {eHat[0]} / 2 ^ {eHat[1]}")
print(f"def fHat : ℚ := {fHat[0]} / 2 ^ {fHat[1]}")
print(f"def tHat : ℚ := {tHat[0]} / 2 ^ {tHat[1]}")
print(f"def etaHat : ℚ := {etaHat[0]} / 2 ^ {etaHat[1]}")
print("def aTab : List (ℕ × ℕ) := " + lean_list(aTab))
print("def gTab : List (ℕ × ℕ) := " + lean_list(gTab))
print("def bTab : List (ℕ × ℕ) := " + lean_list(bTab))
print("def covTable : List CovParam := [")
entries = []
for e in ES:
    v, k0, lamN, kap, bet = best[e]
    kapD = dy_up(kap * (1 + F(1, 2**20)), 30); betD = dy_up(bet * (1 + F(1, 2**20)), 30)
    assert kapExpr(lamN, 20, k0) <= dy(kapD) and betExpr(k0) <= dy(betD)
    bound = piece(lamN, 20, k0, e, dy(kapD), dy(betD))
    entries.append((e, k0, lamN, kapD, betD, bound))
print(",\n".join(f"  ⟨{lamN}, 20, {k0}, {kapD[0]}, {kapD[1]}, {betD[0]}, {betD[1]}⟩" for e, k0, lamN, kapD, betD, bound in entries) + "]")
for e, k0, lamN, kapD, betD, bound in entries:
    print(f"-- rhoMaxR (2 ^ {e}) ≤ {float(bound):.6g}   -- ⟨{lamN}, 20, {k0}, {kapD[0]}, {kapD[1]}, {betD[0]}, {betD[1]}⟩")
