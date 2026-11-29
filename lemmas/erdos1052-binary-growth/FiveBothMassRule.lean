import FiveBothOrdersBase
import FiveBothEnclosure
import FiveNoFiveComponents

namespace FiveBothOrders
open FiveSparseKeys FiveNoFive Finset

/-- Completeness of the three finite tables suffices for the divisor lookup on both supports. -/
theorem row_of_tables {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (enc : ∀q∈ordinary n S, q≤1000000000 → FiveBothPool.poolTree.has q=true)
    (scan : FiveBothPool.poolTree.allUpTo 1000000000 passes=true)
    (ord : ∀q, keptTree.has q=true → q∣2^(padicValNat 2 n)+1 →
       ∃d,(d,q)∈allowed ∧ d∣padicValNat 2 n)
    {q : ℕ} (qp : q.Prime) (cap : q≤1000000000) (hit : q∣2^(padicValNat 2 n)+1) :
    ∃d,(d,q)∈allowed ∧ d∣padicValNat 2 n := by
  have n2 : q≠2 := by
    rintro rfl
    have dv := dvd_pow_self 2 (show padicValNat 2 n≠0 by omega)
    omega
  have om : q∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨qp,to_n qp n2 (hit.trans (seed D)),D.perfect.2.ne'⟩,n2,fun qs => repeated_avoids_seed D qs hit⟩
  exact ord q (kept_of_pass D qp (by have := qp.two_le; omega) cap hit
    (Keys.of_below (enc q om cap) cap scan)) hit

def weight (d : ℕ) := if 7∣d ∧ 7<d then d/7 else d
def scale (q : ℕ) := if q=97378243 then 5 else 1

/-- A product of weights for a segment also certifies coprimality across adjacent segments. -/
structure Checked (xs : List (ℕ × ℕ)) (p : ℕ) : Prop where
  part : ∀ t∈xs, weight t.1 ∣ p
  bound : ∀ t∈xs, weight t.1 ∣ t.1 ∧ (t.2=3 ∨ t.2≤scale t.2*(weight t.1)^2)
  cop : ∀ t∈xs, ∀ u∈xs, t.2≠u.2 → (weight t.1).Coprime (weight u.1)

theorem single (t : ℕ × ℕ)
    (b : weight t.1 ∣ t.1 ∧ (t.2=3 ∨ t.2≤scale t.2*(weight t.1)^2)) :
    Checked [t] (weight t.1) := by
  constructor
  · simpa using dvd_refl (weight t.1)
  · simpa using b
  · simp

theorem combine {l r : List (ℕ × ℕ)} {a b : ℕ} (L : Checked l a) (R : Checked r b)
    (g : a.Coprime b) : Checked (l++r) (a*b) := by
  constructor
  · intro t m
    rcases List.mem_append.mp m with m|m
    · exact dvd_mul_of_dvd_left (L.part t m) _
    · exact dvd_mul_of_dvd_right (R.part t m) _
  · intro t m
    exact (List.mem_append.mp m).elim (L.bound t) (R.bound t)
  · intro t tm u um ne
    rcases List.mem_append.mp tm with tl|tr <;> rcases List.mem_append.mp um with ul|ur
    · exact L.cop t tl u ul ne
    · exact (g.of_dvd_left (L.part t tl)).of_dvd_right (R.part u ur)
    · exact (g.symm.of_dvd_left (R.part t tr)).of_dvd_right (L.part u ul)
    · exact R.cop t tr u ur ne

theorem weighted_mass_of_rows {a P : ℕ} (apos : 0<a) (C : Checked allowed P)
    (row : ∀q∈((2^a+1).primeFactors.filter (·≤1000000000)).erase 3,
      ∃d,(d,q)∈allowed ∧ d∣a) :
    let F := ((2^a+1).primeFactors.filter (·≤1000000000)).erase 3
    (∏q∈F,q)≤(∏q∈F,scale q)*a^2 := by
  classical
  let F := ((2^a+1).primeFactors.filter (·≤1000000000)).erase 3
  let d (q : ℕ) := if h : q∈F then (row q h).choose else 1
  have good (q : ℕ) (m : q∈F) : (d q,q)∈allowed ∧ d q∣a := by
    simpa [d,m] using (row q m).choose_spec
  let wt (q : ℕ) := weight (d q)
  have joint : (∏q∈F,wt q)∣a := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro q qm r rm ne
      exact Nat.coprime_iff_isRelPrime.mp (C.cop (d q,q) (good q qm).1 (d r,r) (good r rm).1 ne)
    · intro q qm
      exact (C.bound (d q,q) (good q qm).1).1.trans (good q qm).2
  calc (∏q∈F,q) ≤ ∏q∈F,(scale q*(wt q)^2) := by
         apply prod_le_prod'
         intro q qm
         exact (C.bound (d q,q) (good q qm).1).2.resolve_left (mem_erase.mp qm).1
       _ = (∏q∈F,scale q)*(∏q∈F,wt q)^2 := by rw [prod_mul_distrib,prod_pow]
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd apos joint) 2)

end FiveBothOrders
#print axioms FiveBothOrders.weighted_mass_of_rows
#print axioms FiveBothOrders.row_of_tables
