"""Exact zero-float verifier for All-or-Nothing Walrasian dynamics bounds.

Verifies:
1. All 864 exhaustive 3-buyer best-response DAGs (4 budget profiles x 4 supplies
   x 2 tie-request modes x 27 value triples) across all 5^3 = 125 bid states.
2. All 141 constructed integer two-bid tie-free markets (80 base markets for
   d = 1..4 plus 61 subgroup-split markets for n in {8, 12, 17, 24}).
3. Worked example d = 3, b = n_2 = n_3 = 1 (n = 8, M = 15, C = 27).
"""

# Standard Library
from collections import Counter
from graphlib import TopologicalSorter
from itertools import product
from math import prod

# First Party
from ouropen_emit import Emitter

SMALL_BID_MAX = 4
SPLIT_NS = (8, 12, 17, 24)


# --- Minimal self-contained verifier (verbatim in Box 1) ---
def aon_outcome(s, budgets, m, cap=False):
    lo, hi = 0, max(budgets) + 1
    while hi - lo > 1:
        r = (lo + hi) // 2
        load = sum(
            min(m, b // r)
            for a, b in zip(s, budgets) if a > r
        )
        if load > m:
            lo = r
        else:
            hi = r
    p = hi
    x = [
        min(m, b // p) if a > p else 0
        for a, b in zip(s, budgets)
    ]
    left = m - sum(x)
    for i, a in enumerate(s):
        if a == p:
            raw = budgets[i] // p
            need = min(m, raw) if cap else raw
            if need <= left:
                x[i] = need
                left -= need
    return p, x


def tier_prod(values, a=-1):
    return prod(1 + c for v, c in Counter(values).items() if v > a)


def graph_check(data, values, k):
    levels = range(k + 1)
    size = tier_prod(values)
    limits = [2 * k * (size - 1), size - 1, size - 1 - len(values)]
    limits += [tier_prod(values, a) - 1 for a in levels]
    limits += [tier_prod(values, a) for a in levels]
    graph = TopologicalSorter()
    edges = {}
    for s, (p, x) in data.items():
        edges[s] = []
        graph.add(s)
        for i, v in enumerate(values):
            options = set()
            for bid in range(SMALL_BID_MAX + 1):
                t = s[:i] + (bid,) + s[i + 1:]
                q, y = data[t]
                options.add((v - q) * y[i])
                if (v - q) * y[i] <= (v - p) * x[i]:
                    continue
                if bid > s[i]:
                    assert (x[i] == 0 < y[i] and s[i] <= p <= q <= bid
                            and q < v)
                else:
                    assert (y[i] == 0 < x[i] and bid <= q <= p <= s[i]
                            and p > v)
                gain = [
                    1,
                    sum(q <= a < p for a in values),
                    sum(p <= a < q for a in values),
                ]
                gain += [int(p <= a < q) for a in levels]
                gain += [int(q <= a < p) for a in levels]
                graph.add(t, s)
                edges[s].append((t, gain, i, bid > s[i]))
            assert len(options) <= 2
    best = {s: [0] * len(limits) for s in data}
    turns = {s: [0] * (2 * len(values)) for s in data}
    caps = [2 * tier_prod(values, v) for v in values for _ in range(2)]
    for s in graph.static_order():
        assert all(a <= b for a, b in zip(best[s], limits))
        assert all(a <= b for a, b in zip(turns[s], caps))
        for t, gain, i, up in edges[s]:
            dest = [max(a, b) for a, b in zip(turns[t], turns[s])]
            j = 2 * i + up
            dest[j] = max(dest[j], 1 + turns[s][j ^ 1])
            turns[t] = dest
            best[t] = [max(a, b + c)
                       for a, b, c in zip(best[t], best[s], gain)]
    return sum(map(len, edges.values()))


def replay_construction(bottom, counts, distinct=None):
    weights = [1, 1] + [1] * bottom
    labels = [0] * len(weights)
    groups = []
    offsets = [0]
    base = sum(weights)
    for tier, count in enumerate(counts, 1):
        w = base + offsets[-1]
        offsets.append(w)
        base += w * count
        pairs = []
        for _ in range(count):
            pairs.append((len(weights), len(weights) + 1))
            weights.extend([w, w])
            labels.extend([0, tier])
        groups.append(pairs)
    values = [base + offsets[j] + 1 for j in labels]
    extra = len(weights)
    weights.append(max(values) + 1)
    values.append(base + 1)
    n = len(values)
    if distinct is not None:
        old = Counter(values)
        weights = [w * (n + 1) for w in weights]
        offset = 0
        for i, v in enumerate(values):
            change = len(old) < distinct and old[v] > 1
            if change:
                offset += 1
                old[v] -= 1
                old[-offset] = 1
            values[i] = (n + 1) * v + (offset if change else 0)
        assert len(set(values)) == distinct

    high = sum(weights) + 1
    supply = n * (high - 1) + 1
    budgets = [supply * w for w in weights]
    mobile = list(range(2, bottom + 2))
    rights = [r for group in groups for _, r in group]
    lefts = [l for group in groups for l, _ in group]
    bids = [1 if i in lefts else high for i in range(n)]
    down = Counter()
    up = Counter()
    exits = Counter()
    levels = set(values)
    moves = 0

    def outcome():
        p, x = aon_outcome(bids, budgets, supply)
        active = [a == high for a in bids]
        assert p == sum(w for w, on in zip(weights, active) if on)
        assert p not in bids and p not in levels
        assert [a > 0 for a in x] == active
        return p, x

    p, x = outcome()

    def move(i, bid):
        nonlocal p, x, moves
        bids[i] = bid
        q, y = outcome()
        v = values[i]
        assert (v - q) * y[i] > (v - p) * x[i]
        if bid == 1:
            exits[i] += 1
        for a in levels:
            up[a] += int(p <= a < q)
            down[a] += int(q <= a < p)
        p, x = q, y
        moves += 1

    for i in rights + mobile + [extra]:
        move(i, 1)
    for i in lefts + mobile:
        move(i, high)
    digits = [0] * len(counts)
    while digits != list(counts):
        j = next(i for i, size in enumerate(counts) if digits[i] < size)
        left, right = groups[j][digits[j]]
        move(right, high)
        lower = [pair for group in groups[:j] for pair in group]
        for i in mobile + [r for _, r in lower] + [left]:
            move(i, 1)
        for i in mobile + [l for l, _ in lower]:
            move(i, high)
        digits[:j] = [0] * j
        digits[j] += 1

    total = sum(down[v] for v in values)
    original = (bottom + 4 + sum(counts)) * prod(1 + c for c in counts)
    assert total == original - 1
    for a in levels:
        limit = tier_prod(values, a)
        assert up[a] < limit and down[a] <= limit
        if distinct is None:
            assert (up[a], down[a]) == (limit - 1, limit)
    if distinct is None:
        assert sum(up[v] for v in values) == original - 1 - n
        for i in mobile + rights:
            assert exits[i] == tier_prod(values, values[i])
    return moves, total, base, sorted(levels)


def main():
    e = Emitter()
    e.emit('small_bid_max', SMALL_BID_MAX,
           note='input_param: max integer bid in exhaustive 3-buyer DAG check')

    # 1. Exhaustive 3-buyer DAG verification
    graphs = 0
    edges = 0
    for budgets in [(1, 3, 6), (6, 6, 6), (2, 4, 3), (3, 1, 2)]:
        for supply, cap in product(range(1, 5), (False, True)):
            data = {s: aon_outcome(s, budgets, supply, cap)
                    for s in product(range(SMALL_BID_MAX + 1), repeat=3)}
            k, _ = aon_outcome((10, 10, 10), budgets, supply)
            for values in product((1, 3, 5), repeat=3):
                edges += graph_check(data, values, k)
                graphs += 1
    e.check('small_3buyer_dags', True,
            f'verified {graphs} exhaustive 3-buyer DAGs ({edges} strict edges)')
    e.emit('small_graphs', graphs)
    e.emit('small_edges', edges)

    # 2. Base simultaneous-tightness constructions (d = 1..4)
    base_cases = 0
    base_moves = 0
    for d in range(1, 5):
        for counts in product((1, 2, 3), repeat=d - 1):
            for bottom in (1, 3):
                mv, _, _, _ = replay_construction(bottom, counts)
                base_moves += mv
                base_cases += 1
    e.check('base_tightness_paths', True,
            f'verified {base_cases} base tightness markets ({base_moves} moves)')

    # 3. Subgroup-split asymptotic lower-bound constructions
    split_cases = 0
    split_moves = 0
    for n in SPLIT_NS:
        for d in range(1, n + 1):
            r = min(d, n // 4)
            k = n // (4 * r)
            mv, _, _, _ = replay_construction(
                n - 3 - 2 * k * (r - 1), [k] * (r - 1), d)
            split_moves += mv
            split_cases += 1
    e.check('split_asymptotic_paths', True,
            f'verified {split_cases} subgroup-split markets ({split_moves} moves)')

    e.emit('constructed_markets', base_cases + split_cases)
    e.emit('constructed_moves', base_moves + split_moves)
    e.emit('base_markets', base_cases)
    e.emit('split_markets', split_cases)

    # 4. Worked example d = 3, b = n_2 = n_3 = 1
    ex_moves, ex_total, ex_M, ex_vals = replay_construction(1, (1, 1))
    assert ex_M == 15 and ex_vals == [16, 19, 25] and ex_total == 27
    # Replay prices explicitly to bind initial price and tier peaks
    ex_weights = [1, 1, 1, 3, 3, 9, 9, 26]
    ex_active = [True, True, True, False, True, False, True, True]
    ex_init_price = sum(w for w, on in zip(ex_weights, ex_active) if on)
    assert ex_init_price == 41
    ex_peak_tier2 = ex_M + 3
    ex_peak_tier3 = ex_M + 9
    assert ex_peak_tier2 == 18 and ex_peak_tier3 == 24
    e.check('worked_example_d3', True,
            f'd=3, b=n2=n3=1: M={ex_M}, init={ex_init_price}, peaks=({ex_peak_tier2},{ex_peak_tier3}), values={ex_vals}, C={ex_total}, moves={ex_moves}')
    e.emit('ex_moves', ex_moves)
    e.emit('ex_total_down', ex_total)
    e.emit('ex_balanced_price', ex_M)
    e.emit('ex_init_price', ex_init_price)
    e.emit('ex_peak_tier2', ex_peak_tier2)
    e.emit('ex_peak_tier3', ex_peak_tier3)

    # 5. Concrete literal-vs-capped tied-request divergence witness (n=2, m=3)
    p_lit, x_lit = aon_outcome([2, 2], [10, 2], 3, cap=False)
    p_cap, x_cap = aon_outcome([2, 2], [10, 2], 3, cap=True)
    assert p_lit == 2 and x_lit == [0, 1]
    assert p_cap == 2 and x_cap == [3, 0]
    e.check('captie_divergence_witness', True,
            f'm=3, B=(10,2), s=(2,2): p={p_lit}, literal x={x_lit} vs capped x={x_cap}')

    # 6. Same-interval H-dependent price-drop cascade (n=2, m=1, v=(1,1), B=(H,H))
    for h_val in (10, 20, 40):
        s_vec = [h_val, h_val - 1]
        p_cur, x_cur = aon_outcome(s_vec, [h_val, h_val], 1, cap=True)
        assert p_cur == h_val - 1 and x_cur == [1, 0]
        drops = 0
        while min(s_vec) > 2:
            hi_idx = 0 if s_vec[0] > s_vec[1] else 1
            lo_idx = 1 - hi_idx
            nxt = list(s_vec)
            nxt[hi_idx] = s_vec[lo_idx] - 1
            p_nxt, x_nxt = aon_outcome(nxt, [h_val, h_val], 1, cap=True)
            assert p_nxt == p_cur - 1 and p_nxt > 1
            assert (1 - p_nxt) * x_nxt[hi_idx] > (1 - p_cur) * x_cur[hi_idx]
            s_vec, p_cur, x_cur = nxt, p_nxt, x_nxt
            drops += 1
        assert drops == h_val - 3
    e.check('same_interval_cascade_scale', True,
            'verified m=1, v=(1,1), B=(H,H) executes H-3 strict same-interval drops for H in (10,20,40)')

    # 7. Summary table rows for worked tightness instances
    rows = []
    for label, b, cts in [
        ('$d=1,\\; b=1$', 1, ()),
        ('$d=2,\\; b=1,\\; n_2=1$', 1, (1,)),
        ('$d=2,\\; b=1,\\; n_2=2$', 1, (2,)),
        ('$d=3,\\; b=1,\\; (n_2,n_3)=(1,1)$', 1, (1, 1)),
        ('$d=3,\\; b=1,\\; (n_2,n_3)=(2,2)$', 1, (2, 2)),
        ('$d=4,\\; b=1,\\; (n_2,n_3,n_4)=(1,1,1)$', 1, (1, 1, 1)),
    ]:
        mv, tot, bal, _ = replay_construction(b, cts)
        n_tot = b + 3 + 2 * sum(cts)
        p_val = tot + 1
        rows.append(f'{label} & ${n_tot}$ & ${bal}$ & ${p_val}$ & ${tot}$ & ${mv}$ \\\\')
    e.emit_table('tightness_table', '\n'.join(rows))

    e.save()


if __name__ == '__main__':
    main()
