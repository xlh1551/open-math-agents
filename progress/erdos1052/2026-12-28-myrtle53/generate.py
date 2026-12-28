"""Emit the universal list of possible outside rows below 58,000."""
from math import isqrt, prod

support = [11, 17, 19, 53, 79]
limit = 58000
rows = {}
for p in range(7, limit, 6):
    if p in [7, 31] + support or any(p%d == 0 for d in range(2, isqrt(p)+1)):
        continue
    y = p+1
    cost = (y & -y).bit_length()-1
    y >>= cost
    for d in support:
        while y%d == 0:
            y //= d
    children = []
    for q in rows:
        if y%q == 0:
            children.append(q)
            y //= q
    if y == 1:
        rows[p] = cost, children

P = prod(rows)
B = P*(2*prod(support))**15
divisors = set()
for p in range(7, limit, 6):
    if p in [7, 31] or p in rows or B%(p+1):
        continue
    divisors.add(next(d for d in range(2, isqrt(p)+1) if p%d == 0))

print('''import Monarda53Complete

namespace FiveSeedForest

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

abbrev MyxRow := ℕ × ℕ × List ℕ

/-- Candidate prime, dyadic cost and ordinary children. The list includes
127 and its possible parents whenever the group permits them. -/
def myxUniverse : List MyxRow := [''')
entries = [f'({p},{cost},{children})' for p, (cost, children) in rows.items()]
print('  ' + ',\n  '.join(', '.join(entries[i:i+4]) for i in range(0, len(rows), 4)) + ']')
print('\ndef myxKeys : List ℕ := myxUniverse.map Prod.fst')
print('def myxDivs : List ℕ := ' + str(sorted(divisors)))
print('def myxP : ℕ := ' + hex(P))
print('''def myxB : ℕ := myxP * lrsA^15

theorem myx_size : myxKeys.length = 153 ∧ myxDivs.length = 35 := by decide +kernel

theorem myx_prod : myxKeys.prod = myxP := by decide +kernel

theorem myx_nonzero : myxB ≠ 0 := by decide +kernel

theorem myx_dvd {p : ℕ} (hit : p ∈ myxKeys) : p ∣ myxP := by
  have aux (L : List ℕ) (h : p ∈ L) : p ∣ L.prod := by
    induction L with
    | nil => simp at h
    | cons q L ih =>
      rw [List.prod_cons]
      rcases List.mem_cons.mp h with e|m
      · rw [e]; exact dvd_mul_right _ _
      exact dvd_mul_of_dvd_right (ih m) _
  rw [←myx_prod]
  exact aux _ hit

#print axioms myx_size
#print axioms myx_prod
#print axioms myx_nonzero
#print axioms myx_dvd

end FiveSeedForest''')
