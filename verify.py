"""Independent finite tests of the paper's formulas. Run with assertions enabled."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Assertions required")
half, quarter = F(1, 2), F(1, 4)
grid = [i*quarter for i in range(13)]
sizes = Counter()


def allocation():
    for k, a, subsidy in product(grid[1::3], grid[::4], grid[::6]):
        # Test continuous service capped at k and a jump of height a.
        for jump in (True, False):
            def qt(v):
                q = a*(v >= k) if jump else a*min(k, v)
                area = a*max(0, v-k) if jump else a*min(v, k)**2/2+a*k*max(0, v-k)
                payment = (k*q if jump else a*min(k, v)**2/2)-subsidy
                assert v*q-payment == area+subsidy
                return q, payment
            for v, w in product(grid, repeat=2):
                q, t = qt(v)
                s, b = qt(w)
                assert v*q-t >= max(0, v*s-b)
                sizes["payment comparisons"] += 1
    for k, a, price in product(grid[1::3], grid[1::4], grid):
        if price < k*a:
            v = (k+price/a)/2
            assert v < k and v*a-price > 0
        elif price > k*a:
            assert k*a-price < 0
    # Two unit slots, one high-memory-only job and two flexible jobs.
    plans = [q for q in product((0, 1, 2), repeat=3)
             if q[0] != 1 and q.count(1) <= 1 and q.count(2) <= 1]
    def solve(v):
        return max(plans, key=lambda q: sum(a*b for a, b in zip(q, v)))
    for v in product(range(4), repeat=3):
        x = solve(v)
        revenue = outside = rest = 0
        for i in range(3):
            def others(q):
                return sum(q[j]*v[j] for j in range(3) if i != j)
            H = max(others(q) for q in plans if q[i] == 0)
            price = H-others(x)
            assert 0 <= price <= v[i]*x[i]
            for w in range(5):
                y = solve(v[:i]+(w,)+v[i+1:])
                assert v[i]*x[i]-price >= v[i]*y[i]-H+others(y)
                sizes["pivot deviations"] += 1
            revenue += price
            outside += H
            rest += others(x)
        for C in range(7):
            assert (revenue >= C) == (C+rest <= outside)
    assert 0-0 < 1 and 1-0 == 1
    for a, b, f in product(grid, grid, grid[:3]):
        if a < b:
            continue
        shares = [x for x in grid if f <= x <= 1-f]
        best = max(a*x+b*(1-x) for x in shares)
        assert best == a-f*(a-b) and (best == a) == (f == 0 or a == b)
        if b > 0:
            assert [x for x in shares if a*x >= a*(1-x) and b*(1-x) >= b*x] == [half]
    assert 3-half*(3-1) == 2


def preemption():
    for p, d, k, g, r in product(grid[1:5], grid[:4]+[F(1,8)], grid[:5],
                                   grid[1:4], (1, 4)):
        e = (1-p)*(1-d)+p*(1-d-k)
        assert e == 1-d-p*k
        M = r*(1-g-d-p*k)
        if e <= 0:
            continue
        cutoff = M/p
        for u in grid+[cutoff]:
            elapsed = 3/e
            bill = elapsed*g*r+elapsed*p*u
            assert elapsed*e == 3 and bill == 3*(g*r+p*u)/e
            assert (bill <= 3*r) == (u <= cutoff)
            assert (bill < 3*r) == (u < cutoff)
            sizes["tier choices"] += 1
        assert (g*r/e >= r) == (d+p*k >= 1-g)
        for L, a in product((F(0), F(1)), (F(1), F(5))):
            if r*k+L > 0:
                assert (p*L < M) == (p < r*(1-g-d)/(r*k+L))
            for B in (F(1), F(2), F(5)):
                exists = False
                for b in (L, a, cutoff, (L+min(a,cutoff))/2, F(3), F(4)):
                    # Worst accepted urgency occurs at the right endpoint.
                    good = L <= b and p*(a-b) > 0 and (g*r+p*b)/e < r
                    assert good == (L <= b < min(cutoff, a))
                    exists |= good and 1+p*b <= B
                    sizes["funding tests"] += 1
                assert exists == (L < a and p*L < M and 1+p*L <= B)
    for b, cut in product(grid, repeat=2):
        types = grid+[(b+cut)/2, cut+1]
        def pay(u, w):
            return b-u if w <= cut else 0
        assert all(pay(u, u) >= pay(u, w) for u, w in product(types, repeat=2)) == (b == cut)
    e = 1-F(1,8)-quarter*half
    assert e == F(3,4) and (4*e-2)/quarter == 4 and (2+quarter)/e == 3
    assert (2+quarter*3)/e < 4 == (2+quarter*4)/e and 3 < 5


def routing():
    for m, n in product(range(41), repeat=2):
        assert 3*n*(m+1) <= m*m+5*n*n
        for a, b in ((0, 1), (1, 0), (half, quarter)):
            assert 3*n*(a*(m+1)+b) <= m*(a*m+b)+5*n*(a*n+b)
            sizes["atomic inequalities"] += 1
    menu = [[{i, 3+i}, {(i+1)%3, (i+2)%3, 3+(i+1)%3}] for i in range(3)]
    def evaluate(x):
        paths = [menu[i][s] for i, s in enumerate(x)]
        counts = Counter(j for path in paths for j in path)
        bills = [sum(counts[j] for j in path) for path in paths]
        return bills, sum(bills), sum(n*(n+1)//2 for n in counts.values())
    costs, equilibria = [], []
    for x in product((0,1), repeat=3):
        bills, total, phi = evaluate(x)
        costs.append(total)
        ne = True
        for i in range(3):
            alt, _, pot = evaluate(x[:i]+(1-x[i],)+x[i+1:])
            assert pot-phi == alt[i]-bills[i]
            ne &= bills[i] <= alt[i]
        if ne:
            equilibria.append(total)
    assert evaluate((1,1,1))[0] == [5]*3 and max(equilibria) == 15
    assert min(costs) == 6 and F(max(equilibria), min(costs)) == F(5,2)
    for a, b, x, y in product(grid[::2], grid[::2], grid, grid):
        marginal = a*x+b+a*x
        assert 4*y*(a*x+b) <= x*(a*x+b)+4*y*(a*y+b)
        gap = y*(a*y+b)-x*(a*x+b)
        assert gap == (y-x)*marginal+a*(y-x)**2
        if (y-x)*marginal >= 0:
            assert gap >= 0
        sizes["fluid inequalities"] += 1
    points = [F(j,32) for j in range(33)]
    for rho, tau in product([1+F(i,8) for i in range(33)], [F(i,16) for i in range(33)]):
        c = rho/2+tau
        def J(x):
            return x*x+c*(1-x)
        eq = [x for x in points if (x == 0 or x <= c) and (x == 1 or x >= c)]
        toll = [x for x in points if (x == 0 or 2*x <= c) and (x == 1 or 2*x >= c)]
        opt = min(points, key=J)
        assert eq == [min(c,1)] and toll == [opt] == [min(c/2,1)]
        assert all(J(x)-J(opt) >= (x-opt)**2 for x in points)
        ratio = J(eq[0])/J(opt)
        assert ratio == (4/(4-c) if c <= 1 else 4/(c*(4-c)) if c <= 2 else 1)
        assert ratio <= F(4,3) and (ratio == F(4,3)) == (rho+2*tau == 2)
        if c == 1:
            assert J(1) == 1 and J(half) == F(3,4)
        def D(n):
            return half*n**2+(2-n)*c
        ns = [n for n in range(3) if (not n or half*n <= c) and (n == 2 or c <= half*(n+1))]
        assert ns == [n for n, ok in enumerate((c == half, c <= 1, c >= 1)) if ok]
        best = min(map(D, range(3)))
        assert best == min(c+half,2)
        assert min(map(D, ns)) == D(1 if c <= 1 else 2)
        assert max(map(D, ns)) == D(1 if c < 1 else 2)
        for n in ns:
            assert 3*D(n) <= 4*best and (3*D(n) == 4*best) == (n == 2 and c == 1)
        if (rho, tau) == (F(3,2), quarter):
            assert c == 1 and ns == [1,2] and D(1) == F(3,2) and D(2)/best == F(4,3)
        sizes["speed/friction pairs"] += 1


def contracts():
    for value, price, charge, b, u in product(grid[::3], repeat=5):
        settlement = price-charge
        assert (settlement >= 0) == (charge <= price)
        net = value-charge-settlement+quarter*max(0,b-u)
        assert net == value-price+quarter*max(0,b-u)
        if price <= value:
            assert net >= 0
        sizes["settlements"] += 1

    # Compare a truthful admission maximizing gross value plus rival value
    # against every rival outcome, with independent interruption reports.
    for v, rival, alt, u, b, report in product(grid[::4], repeat=6):
        H = max(rival, alt)
        feasible = [(0,H), (1,rival), (2,alt)]
        q, others = max(feasible, key=lambda pair: v*pair[0]+pair[1])
        def net(qty, other, w):
            charge = qty*half
            fee = H-other-charge
            return v*qty-charge-fee+quarter*(b-u)*(w <= b)
        assert net(q,others,u) >= 0
        for qty, other in feasible:
            assert net(q,others,u) >= net(qty,other,report)
        if u <= b < 5:
            static = H-1
            dynamic = v*q+others-F(3,4)+quarter*(5-u)
            assert dynamic > static
        sizes["joint contracts"] += 1


allocation()
preemption()
routing()
contracts()
for name, count in sizes.items():
    print(f"{name}: {count}")
if Path("main.tex").exists():
    names = [n for p in Path("GpuClusterGames").glob("*.lean")
             for n in re.findall(r"^theorem\s+(\w+)", p.read_text(), re.M)]
    mapped = re.findall(r"\\decl\{(\w+)\}", Path("main.tex").read_text())
    assert Counter(mapped) == Counter(names), (set(names)-set(mapped), set(mapped)-set(names))
    print(f"Manuscript map: {len(names)} declarations, each listed once")
print("PASS: exact rational grids, deviations, phase boundaries and witnesses")
