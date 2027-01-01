"""Exercise simultaneous, separated repairs in one connected graph.

Each target uses a short cyclic shift of the same vertex set. Removing
several edges creates repeated holes at individual vertices. The reserve
choices come from this graph itself. No auxiliary components are added.
"""
from collections import Counter, defaultdict
from random import Random


def ball(adj, seeds, radius):
    zone = set(seeds)
    frontier = set(seeds)
    for _ in range(radius):
        frontier = {v for u in frontier for v in adj[u]} - zone
        zone |= frontier
    return zone


def simulate(m, degree, seed):
    rng = Random(seed)
    labels = range(degree)  # zero is the hidden dummy
    queries = range(1, degree)
    assert m % degree == 0

    def right(a, i):
        return m + (a + i) % m

    # Force both repeated and distinct holes across labels, leaving
    # the shifts 0 and 1 intact near a few holes for connectivity.
    left = {i: set(rng.sample(range(30, 130), 3)) for i in labels}
    for i in range(2, degree):
        left[i].update([5, 16 - i])
    retained, lost, holes = set(), [], set()
    adj = defaultdict(set)
    for i in labels:
        rights = [right(a, i) for a in sorted(left[i])]
        rng.shuffle(rights)
        lost.extend((i, a, b) for a, b in zip(sorted(left[i]), rights))
        holes.update(left[i])
        holes.update(rights)
        for a in range(m):
            if a not in left[i]:
                b = right(a, i)
                retained.add((i, a, b))
                adj[a].add(b)
                adj[b].add(a)
    # Verify full connectivity of the original retained graph.
    seen, todo = {0}, [0]
    while todo:
        for v in adj[todo.pop()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    assert len(seen) == 2*m
    assert len(holes) < 2*len(lost)

    blocked = ball(adj, holes, 10)
    jobs = []
    for i, a, b in lost:
        for x in range(m):
            z = right(x, i)
            if x not in blocked and z not in blocked and (i, x, z) in retained:
                jobs.append((i, a, b, x, z))
                blocked |= ball(adj, [x, z], 10)
                break
        else:
            raise AssertionError("No reserve")
    for i, _, _, x, z in jobs:
        retained.remove((i, x, z))
    final = retained.copy()
    for i, a, b, x, z in jobs:
        final.update(((i, a, z), (i, x, b)))
    assert len({(a, b) for i, a, b in final}) == m * degree == len(final)
    assert Counter((i, a) for i, a, b in final) == Counter((i, a) for i in labels for a in range(m))
    assert Counter((i, b) for i, a, b in final) == Counter((i, b) for i in labels for b in range(m, 2*m))
    counts = Counter()
    for y in queries:
        def reply(v):
            return (v if v < m else v - m - y) % degree

        # Assign each vertex to its class under retained y-edges.
        part = list(range(2*m))
        for i, a, b in retained:
            assert (reply(a) == reply(b)) == (i == y)
            if i == y:
                part[b] = a
        old = {v: reply(v) for v in part}
        new = old.copy()
        adj_class = defaultdict(set)
        for i, a, b in retained:
            if i != y:
                u, v = part[a], part[b]
                assert u != v
                adj_class[u].add(v)
                adj_class[v].add(u)
        occupied = set()
        fixed = {part[k] for k in holes}
        for i, a, b, x, z in jobs:
            a, b, x, z = (part[k] for k in (a, b, x, z))
            assert x != z
            region = {x, z} | adj_class[x] | adj_class[z]
            assert not (region & (occupied | fixed))
            assert all(adj_class[v].isdisjoint(occupied) for v in region)
            occupied |= region
            if i == y:
                assert x not in adj_class[z]
                targets = old[b], old[a]
                counts['same' if targets[0] == targets[1] else 'different'] += 1
                for v in region - {x, z}:
                    if old[v] in targets:
                        new[v] = degree + targets.index(old[v])
                new[x], new[z] = targets
            else:
                new[x], new[z] = degree, degree + 1
                counts['negative'] += 1
        assert all(new[v] == old[v] for v in fixed)
        for i, a, b in final:
            assert (new[part[a]] == new[part[b]]) == (y == i)
        counts['tests'] += len(final)
    counts['repairs'] += len(jobs)
    return counts


if __name__ == "__main__":
    total = Counter()
    for degree in (4, 8):
        for seed in (17, 29, 31, 47):
            total += simulate(4096, degree, seed)
    assert total["same"] > 0 and total["different"] > 0 and total["negative"] > 0
    for kind, n in sorted(total.items()):
        print(kind, n)
    print("All simultaneous repairs passed.")
