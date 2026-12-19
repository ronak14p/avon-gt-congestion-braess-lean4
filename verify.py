"""Exact finite tests and deterministic TikZ output. Python standard library only."""
from fractions import Fraction as F
from pathlib import Path
from itertools import pairwise
from collections import Counter
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ROOT = Path(__file__).resolve().parent
counts = Counter()
# Two outer paths and a bridge path. Edges 2 and 3 have constant cost d.
W = ((0, 2), (3, 1), (0, 4, 1))
P = ((2,), (0,))


def formula(n, g, t, j):
    k = (n+j+1)//2
    return k+g*j+t*(k-1+g*(j-1))


def q(n, j):
    return ((n+j)**2+(n+j)%2)//2


def hazard(n, g, j):
    return F(q(n, j)-q(n, 0), j)+g*j


def cost(n, g, d, j):
    return q(n, j)+g*j*j+d*(n-j)


def critical(n, j):
    return F(n-1-(n+j+1)%2, 2)+F((n+j)%2-n%2, 2*j)


def rank(n, g, t, d, weak):
    # Two arithmetic progressions. 'weak' counts entries at the tie.
    total = 0
    for j in [1, 2]:
        a = (d-formula(n, g, t, j))/((1+t)*(1+2*g))
        number = a//1+1 if weak else -((-a)//1)
        total += max(0, min(number, (n-j)//2+1))
    return total


def peak(n, g):
    d = (1+g)*n
    m = rank(n, g, F(1), d, False)
    return F(cost(n, g, d, n), cost(n, g, d, m))


def direct(n, paths, g, t):
    """Compute a Nash interval in d from actual post-move bills, with no balance assumption."""
    states = []
    slopes = [F(1), F(1), F(0), F(0), g]
    def load(x):
        return tuple(sum(a for a, path in zip(x, paths) if e in path) for e in range(5))

    def bill(l, path):
        return sum(slopes[e]*(l[e]+t*(l[e]-1)) for e in path)

    def potential(l):
        return sum(a*(F(k*(k+1), 2)+t*F(k*(k-1), 2)) for a, k in zip(slopes, l))

    states_iter = ((n-j, j) for j in range(n+1)) if paths == P else (
        (a, n-j-a, j) for j in range(n+1) for a in range(n-j+1))
    for x in states_iter:
        l = load(x)
        physical = sum(a*k*k for a, k in zip(slopes, l))
        phi = potential(l)
        if t == 1:
            assert phi == physical
        lower, upper, ok = F(0), None, True
        for i, path in enumerate(paths):
            if x[i] == 0:
                continue
            for k, alt in enumerate(paths):
                if k == i:
                    continue
                moved = list(x)
                moved[i] -= 1
                moved[k] += 1
                ll = load(moved)
                delta = bill(ll, alt)-bill(l, path)
                assert potential(ll)-phi == delta
                sign = ll[2]+ll[3]-l[2]-l[3]
                assert sign == int(k != len(paths)-1)-int(i != len(paths)-1)
                if sign == 1:
                    lower = max(lower, -delta)
                elif sign == -1:
                    upper = delta if upper is None else min(upper, delta)
                else:
                    ok &= delta >= 0
                counts["deviations"] += 1
        states.append((x, physical, lower, upper, ok))
    return states


def samples(breaks):
    b = sorted({F(0)} | set(breaks))
    return b + [(a+c)/2 for a, c in pairwise(b)] + [b[-1]+1]


def check(n, paths, g):
    wheat = paths == W
    data = {t: direct(n, paths, g, t) for t in (F(0), F(1, 2), F(1), F(3, 2))}
    steps = {t: [formula(n, g, t, j) if wheat else j+t*(j-1)
                 for j in range(1, n+1)] for t in data}
    breaks = set().union(*steps.values())
    for states in data.values():
        for _, _, a, b, _ in states:
            breaks.add(a)
            if b is not None and b >= 0:
                breaks.add(b)
    if wheat:
        H = [None]+[hazard(n, g, j) for j in range(1, n+1)]
        breaks.update(H[1:])
        for j in range(1, n):
            assert H[j]-steps[0][j] == critical(n, j)-g
        assert all(a < b for a, b in zip(steps[0], H[1:]))
        bound = peak(n, g)
    else:
        bound = F(n*n, n*n-n*n//4)
    max_seen = 0
    possible, universal = [False], [False]
    for d in sorted(samples(breaks)):
        physical = {x: base+(n-x[-1])*d for x, base, *_ in data[0]}
        best = min(physical.values())
        opt = {x for x in physical if physical[x] == best}
        for t, states in data.items():
            eq = {x for x, _, a, b, ok in states if ok and a <= d and (b is None or d <= b)}
            l = sum(a < d for a in steps[t])
            r = sum(a <= d for a in steps[t])
            if wheat:
                assert (l, r) == (rank(n, g, t, d, False), rank(n, g, t, d, True))
            assert eq == {x for x in physical if l <= x[-1] <= r and
                          (not wheat or abs(x[0]-x[1]) <= 1)}
            if t == 1:
                assert eq == opt
            if t == 0:
                worst = max(physical[x] for x in eq)
                assert worst <= bound*best
                if best:
                    max_seen = max(max_seen, worst/best)
                if wheat:
                    baseline = min(c for x, c in physical.items() if x[-1] == 0)
                    assert baseline == cost(n, g, d, 0)
                    harm = {x[-1] for x in eq if physical[x] > baseline}
                    assert harm == {j for j in range(1, n+1) if steps[0][j-1] <= d < H[j]
                                    and (j == n or d <= steps[0][j])}
                    possible.append(bool(harm))
                    universal.append(all(physical[x] > baseline for x in eq))
                    assert bool(harm) == (r > 0 and d < H[r])
                    assert (len(harm) == r-l+1) == (l > 0 and d < H[l])
                else:
                    assert worst <= d*n
            counts["equilibrium sets"] += 1
        counts["parameter cells and points"] += 1
    assert max_seen == bound
    if wheat:
        components = lambda flags: sum(b and not a for a, b in pairwise(flags))
        cutoffs = [critical(n, j) for j in range(1, n)]
        assert (min(cutoffs), max(cutoffs)) == (n//2-1, n//2)
        assert components(possible) == 1+sum(g > v for v in cutoffs)
        assert components(universal) == 1+sum(g >= v for v in cutoffs)
        assert (components(possible) == n) == (g > n//2)
        assert (components(universal) == n) == (g >= n//2)
        counts["component counts"] += 2
        assert bound <= F(4*n*n, 3*n*n+n%2)
        for t in data:
            if t != 1:
                d = (steps[t][-1]+steps[1][-1])/2
                assert (steps[t][-1] <= d) != (steps[1][-1] <= d)
    counts["families"] += 1


def fmt(q):
    # Round only display coordinates, via integer arithmetic.
    return str(round(q*10000)//10000)+"."+str(round(q*10000)%10000).zfill(4)


def diagrams():
    rows = [r"\begin{tikzpicture}[x=1cm,y=1cm,font=\small]"]
    for row, g in enumerate(map(F, [0, 2, 3, 5])):
        n, y = 6, -row*1.08
        X = lambda v: fmt(11*v/42)
        rows.append(rf"\node[anchor=east] at (-.14,{y}) {{$g={g}$}};")
        rows.append(rf"\draw[gray!55] (0,{y})--(11,{y});")
        for j in range(1, n+1):
            a = formula(n, g, F(0), j)
            b = min(hazard(n, g, j), formula(n, g, F(0), j+1)) if j<n else hazard(n,g,j)
            rows.append(rf"\draw[line width=4pt,sea] ({X(a)},{y})--({X(b)},{y});")
        for j in range(1, n+1):
            a = formula(n, g, F(0), j)
            rows.append(rf"\fill[ink] ({X(a)},{y}) circle(1.45pt);")
            b = hazard(n,g,j)
            if j == n or b < formula(n,g,F(0),j+1):
                rows.append(rf"\draw[clay,fill=white] ({X(b)},{y}) circle(1.7pt);")
    for i in range(0,43,6):
        rows.append(rf"\node[below] at ({X(F(i))},-3.48) {{{i}}};")
    rows += [r"\node at (11.55,-3.7) {$d$};", r"\end{tikzpicture}"]
    (ROOT/"windows.tex").write_text("\n".join(rows)+"\n")
    rows = [r"\begin{tikzpicture}[x=2.1cm,y=42cm,font=\small]"]
    for i in range(6):
        rows.append(rf"\node[below] at ({i},0) {{{i}}};")
    for i in range(125, 135, 2):
        y = fmt(F(i-125,100))
        rows.append(rf"\draw[gray!30] (0,{y})--(5,{y});\node[left] at (0,{y}) {{1.{i-100}}};")
    for n, color in ((7,"clay"),(8,"sea")):
        points = [(fmt(g),fmt(peak(n,g)-F(5,4))) for g in (F(i,40) for i in range(201))]
        rows.append(rf"\draw[{color},line width=1.1pt] "+"--".join(f"({x},{y})" for x,y in points)+";")
        rows.append(rf"\node[{color},right] at (5,{fmt(peak(n,F(5))-F(5,4)+(F(1,200) if n==7 else -F(1,200)))}) {{$n={n}$}};")
    rows += [r"\node at (5.4,-.006) {$g$};",r"\end{tikzpicture}"]
    (ROOT/"peaks.tex").write_text("\n".join(rows)+"\n")


def audit():
    names = []
    for file in ("Network.lean", "Braess.lean", "Audit.lean"):
        code = (ROOT/file).read_text()
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", code)
        names += re.findall(r"^theorem (\w+)", code, re.M)
    assert len(set(names)) == len(names)
    assert (ROOT/"Audit.lean").read_text().splitlines()[2:] == [
        f"#print axioms Braess.{x}" for x in names]
    assert (ROOT/"axioms.txt").read_text().splitlines() == [
        f"'Braess.{x}' depends on axioms: [propext, Classical.choice, Quot.sound]" for x in names]
    print(f"PASS  {len(names)} theorem receipts and source scan")


if __name__ == "__main__":
    audit()
    for n in range(4, 11):
        check(n, P, F(0))
        for g in sorted({F(0), F(1,3), F(1), F(n+1)} |
                        {critical(n,j) for j in range(1,n)}):
            check(n, W, g)
    for name, number in sorted(counts.items()):
        print(f"PASS  {number} {name}")
    diagrams()
    print("PASS  windows.tex and peaks.tex")
