"""Finite tests of the coding in section 4, independent of any stability library.

Each abstract point is replaced by a subspace over the field with 101
elements.  We recover the circuits from ranks without using the row labels.
This checks finite examples only.  It does not decide orthogonality,
construct countable models, or certify the model-theoretic arguments.
"""
from itertools import combinations, product
from random import Random

P = 101


def require(test):
    if not test:
        raise AssertionError("finite recovery failed")


def extend(basis, vectors):
    """Extend a sparse row echelon basis. Return None at a dependent vector."""
    basis = basis.copy()
    for v in vectors:
        v = v.copy()
        while v:
            j = min(v)
            if j not in basis:
                inv = pow(v[j], -1, P)
                basis[j] = {k: x * inv % P for k, x in v.items()}
                break
            t = v[j]
            for k, a in basis[j].items():
                z = (v.get(k, 0) - t * a) % P
                if z:
                    v[k] = z
                else:
                    v.pop(k, None)
        else:
            return None
    return basis


def example(r, width, ell):
    """Two disjoint rows. The first dependence occurs at ell blocks."""
    data = []
    for j in range(2):
        for i in range(width):
            v = {(j, -1, t): pow(i + 1, t, P) for t in range(ell - 1)}
            if r == 1:
                data.append((j, i, [v, {(j, i, 0): 1}]))
            else:
                for t in range(r - 1):
                    data.append((j, i, [{(j, i, t): 1}]))
                    v[(j, i, t)] = 1
                data.append((j, i, [v]))
    Random(10000 * r + 100 * width + ell).shuffle(data)
    return data


def extract(sets):
    """Enumerate all independent subsets, then the minimal failures."""
    good = {0: {}}
    for j, group in enumerate(sets):
        for code, basis in list(good.items()):
            extended = extend(basis, group)
            if extended is not None:
                good[code | (1 << j)] = extended
    edges = set()
    for mask in range(1, 1 << len(sets)):
        if mask in good:
            continue
        members = [j for j in range(len(sets)) if mask >> j & 1]
        if all((mask ^ (1 << j)) in good for j in members):
            edges.add(frozenset(members))
    components = [{i} for i in range(len(sets))]
    for edge in edges:
        touch = [c for c in components if c & edge]
        components = [c for c in components if not c & edge] + [set.union(*touch)]
    return edges, components


def decode(labels, width):
    d = set(labels)
    require(len(d) == width and {v // 2 for v in d} == set(range(width)))
    return tuple(v % 2 for v in sorted(d))


def main():
    num = masks = pairs = edge_count = 0
    for r, width in [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 2),
                     (2, 3), (2, 4), (3, 2), (4, 2)]:
        for ell in range(2, width + 1):
            data = example(r, width, ell)
            edges, parts = extract([subspace for _, _, subspace in data])
            expected = {frozenset(k for k, (h, i, _) in enumerate(data)
                                  if h == j and i in cols)
                        for j in (0, 1) for cols in combinations(range(width), ell)}
            require(edges == expected and len(parts) == 2)
            for x, y in product(product((0, 1), repeat=width), repeat=2):
                rows = (x, y)
                heights = [2 * i + rows[j][i] for j, i, _ in data]
                read = {decode((heights[k] for k in part), width) for part in parts}
                require(read == set(rows))
                pairs += 1
            num += 1
            masks += 1 << len(data)
            edge_count += len(edges)

    # An ungrouped histogram loses the correlation between bits in one row.
    def bag(rows):
        return sorted(2 * i + v for row in rows for i, v in enumerate(row))
    a = {(0, 0), (1, 1)}
    b = {(0, 1), (1, 0)}
    require(bag(a) == bag(b) and a != b)
    # Nonzero and nonmonotone initial dimensions in the one-point coding.
    cases = 0
    for initial in product(range(4), repeat=5):
        m = []
        for h in initial:
            m.append(max(h, m[-1] + 2 if m else 0))
        seen = set()
        for bits in product((0, 1), repeat=5):
            increments = [z + bit - h for z, h, bit in zip(m, initial, bits)]
            require(min(increments) >= 0)
            final = frozenset(h + u for h, u in zip(initial, increments))
            require(tuple(int(z + 1 in final) for z in m) == bits)
            seen.add(final)
            cases += 1
        require(len(seen) == 32)
    print("subspace layouts", num)
    print("subsets classified", masks)
    print("minimal dependent sets", edge_count)
    print("two-row words decoded", pairs)
    print("one-point dimension assignments", cases)
    print("negative control: ungrouped labels collide as expected")


if __name__ == "__main__":
    main()
