"""Check the forest inequality on ordered forests and the arithmetic behind a paid step."""
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit("Assertions required")

forests = cases = tight = nested = 0
for n in range(7):
    # Label a parent before its children. A zero parent marks a root.
    # Vertex i has parent parents[i-1], chosen among 0 through i-1.
    for parents in product(*(range(i+1) for i in range(n))):
        forests += 1
        roots = parents.count(0)
        children = [parents.count(i) for i in range(1, n+1)]
        assert roots + sum(children) == n
        # 0 unpaid, 1 paid, 2 paid and selected. Use the minimum possible
        # cost and the minimum Mersenne count for each labelling.
        for label in product(range(3), repeat=n):
            K = n - label.count(0)
            M = sum(a == c == 0 for a, c in zip(label, children))
            lhs = roots + sum(c for a, c in zip(label, children) if a == 2)
            assert lhs <= K + M
            cases += 1
            tight += lhs == K + M
            nested += any(p and label[p-1] == a == 2 for p, a in zip(parents, label))
assert 0 < nested and 0 < tight < cases
print("Ordered forests, labellings, equality cases, selected parent-child cases",
      forests, cases, tight, nested)

# Test arithmetic inclusions separately from the abstract inequality.
tests = 0
for f in range(13, 3000, 6):
    if f % 7 == 0 or any(f % i == 0 for i in range(2, isqrt(f)+1)):
        continue
    t = 5*f+2
    q, rem = divmod(2**t+1, 3)
    child, rem3 = divmod(2**f+1, 3)
    assert rem == rem3 == 0 and (q+1) % 11 == 0
    assert child > 1 and child % 3 and (q+1) % child == 0
    tests += 1
assert tests
print("Reduced tests of the shifted divisibilities", tests)
