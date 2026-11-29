import FiveNoFiveAbundancy
import FiveNoFiveComponents

namespace FiveNoFive
open Finset

/-- Multiplying the local inequalities cancels every child weight at most once. -/
theorem forest_product_budget (A T : Finset ℕ) (kids : ℕ → Finset ℕ)
    (U V : ℕ → ℚ) (within : A ⊆ T)
    (closed : ∀ p ∈ A, kids p ⊆ A)
    (unique : Set.PairwiseDisjoint (↑A) kids)
    (hU : ∀ p ∈ T, 1 ≤ U p) (hV : ∀ p ∈ T, 1 ≤ V p)
    (step : ∀ p ∈ T, (1 + 1/(p:ℚ)) * V p ≤ U p * ∏ q ∈ kids p, V q) :
    abundance A ≤ ∏ p ∈ T, U p := by
  classical
  have inside : A.biUnion kids ⊆ A := by
    intro q hq
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp hq
    exact closed p hp h
  have vs : (∏ p ∈ A, ∏ q ∈ kids p, V q) ≤ ∏ q ∈ A, V q := by
    rw [← prod_biUnion unique]
    exact prod_le_prod_of_subset_of_one_le inside
      (fun _ h => zero_le_one.trans (hV _ (within (inside h))))
      (fun _ h _ => hV _ (within h))
  have us : (∏ p ∈ A, U p) ≤ ∏ p ∈ T, U p :=
    prod_le_prod_of_subset_of_one_le within
      (fun _ h => zero_le_one.trans (hU _ (within h))) (fun _ h _ => hU _ h)
  have mulbound := prod_le_prod (s:=A)
    (fun p hp => mul_nonneg (by positivity : (0:ℚ) ≤ 1 + 1/(p:ℚ))
      (zero_le_one.trans (hV p (within hp)))) (fun p hp => step p (within hp))
  simp only [prod_mul_distrib] at mulbound
  have vpos : 0 < ∏ q ∈ A, V q :=
    prod_pos fun q hq => zero_lt_one.trans_le (hV q (within hq))
  apply le_of_mul_le_mul_right _ vpos
  exact mulbound.trans (mul_le_mul us vs
    (prod_nonneg fun p hp => prod_nonneg fun q hq =>
      zero_le_one.trans (hV q (within (closed p hp hq))))
    (prod_nonneg fun p hp => zero_le_one.trans (hU p hp)))

/-- A numerical certificate may choose any subset of the ordinary factors of p+1. -/
theorem low_forest_product {n t : ℕ} {S : Finset ℕ} (D : Data n S)
    (T : Finset ℕ) (kids : ℕ → Finset ℕ) (U V : ℕ → ℚ)
    (within : small (ordinary n S) t ⊆ T)
    (child : ∀p∈T, ∀q∈kids p, q.Prime ∧ q≠2 ∧ q∉S ∧ q∣p+1 ∧ q≤p)
    (hU : ∀ p ∈ T, 1 ≤ U p) (hV : ∀ p ∈ T, 1 ≤ V p)
    (step : ∀p∈T, (1 + 1/(p:ℚ)) * V p ≤ U p * ∏ q ∈ kids p, V q) :
    abundance (small (ordinary n S) t) ≤ ∏ p ∈ T, U p := by
  let A := small (ordinary n S) t
  have memO : A ⊆ ordinary n S := filter_subset _ _
  have closed (p : ℕ) (hp : p∈A) : kids p ⊆ A := by
    intro q hq
    obtain ⟨qp,q2,qS,qd,qle⟩ := child p (within hp) q hq
    obtain ⟨pn,p2,pS⟩ := mem_filter.mp (memO hp)
    have qn := ordinary_successor D (Nat.prime_of_mem_primeFactors pn) p2 pS
      (Nat.dvd_of_mem_primeFactors pn) qp q2 qd
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩,q2,qS⟩,
      qle.trans (mem_filter.mp hp).2⟩
  apply forest_product_budget A T kids U V within closed _ hU hV step
  intro p hp r hr distinct
  apply disjoint_left.mpr
  intro q hqp hqr
  exact distinct ((actual_forest D).unique p (memO hp) r (memO hr) q (memO (closed p hp hqp))
    (child p (within hp) q hqp).2.2.2.1 (child r (within hr) q hqr).2.2.2.1)

end FiveNoFive
#print axioms FiveNoFive.low_forest_product
