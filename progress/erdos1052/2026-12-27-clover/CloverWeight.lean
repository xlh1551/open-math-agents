import CloverBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q p r K k : ℕ} {S V : Finset ℕ}

/-- Reduce the boost of just one vertex if its parents have large
multipliers. This also applies when there is no parent. -/
def clvBoost (q K x : ℕ) : ℚ :=
  if x = q then (q:ℚ)/(q-2/(K:ℚ)) else chrBoost false x

def clvGain (q K : ℕ) : ℚ := ((q:ℚ)-2/(K:ℚ))/(q-chrC false q)

theorem clv_positive (h : 1 < q) (lo : 2 ≤ K) : 0 < (q:ℚ)-2/(K:ℚ) := by
  have two : (2:ℚ) ≤ K := by exact_mod_cast lo
  have le : (2:ℚ)/K ≤ 1 := (div_le_one (by positivity)).mpr two
  exact sub_pos.mpr (le.trans_lt (by exact_mod_cast h))

theorem clv_boost (q : ℕ) (lo : 2 ≤ K) (h : 1 < p) : 1 ≤ clvBoost q K p := by
  unfold clvBoost
  split_ifs with e
  · subst p
    exact (one_le_div (clv_positive h lo)).mpr (sub_le_self _ (by positivity))
  exact chr_boost false h

theorem clv_step (h : 1 < q) (lo : 2 ≤ K) (le : K ≤ k) (eq : p+1 = q*k) :
    1 ≤ chrY false p * clvBoost q K q := by
  have cast : (p:ℚ)+1 = q*(k:ℚ) := by exact_mod_cast eq
  have two : (2:ℚ) ≤ K := by exact_mod_cast lo
  have lift : (K:ℚ) ≤ k := by exact_mod_cast le
  have gamma : (2:ℚ) ≤ (2/(K:ℚ))*k :=
    (div_le_iff₀ (by linarith only [two, lift] : (0:ℚ) < k)).mp
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) lift)
  have gain := mul_le_mul_of_nonneg_left gamma (by positivity : (0:ℚ) ≤ q)
  have cost := mul_le_mul_of_nonneg_right (chr_unit false p).2 (by positivity : (0:ℚ) ≤ q)
  rw [clvBoost, if_pos rfl, chrY, div_mul_div_comm,
    one_le_div (mul_pos (by positivity) (clv_positive h lo)), cast,
    show (p:ℚ) = q*(k:ℚ)-1 by linarith only [cast]]
  linarith only [gain, cost]

theorem clv_exchange (h : 1 < q) (lo : 2 ≤ K) (qm : q ∈ V) :
    clvGain q K * (∏ x ∈ V, clvBoost q K x) = ∏ x ∈ V, chrBoost false x := by
  have rest : (∏ x ∈ V.erase q, clvBoost q K x) = ∏ x ∈ V.erase q, chrBoost false x := by
    apply prod_congr rfl
    intro x xm
    exact if_neg (mem_erase.mp xm).1
  rw [←mul_prod_erase V (clvBoost q K) qm, ←mul_prod_erase V (chrBoost false) qm, rest,
    ←mul_assoc, clvBoost, if_pos rfl, clvGain, div_mul_div_comm, mul_comm ((q:ℚ)-2/(K:ℚ)),
    mul_div_mul_right _ _ (clv_positive h lo).ne']
  rfl

/-- A missing parent implies a quantitative improvement of the uniform
terminal lower bound. The least-child injection pays each boost once. -/
theorem clv_weight (D : Data n S) (C : chrClosed n S V)
    (qm : q ∈ V) (lo : 2 ≤ K)
    (limit : ∀ p ∈ V, ∀ k : ℕ, p+1 = q*k → (∀ x ∈ V, x ∣ p+1 → q ≤ x) → K ≤ k) :
    clvGain q K * (∏ x ∈ arn_terminals V, chrY false x) ≤ arnRatio V := by
  have pr (x : ℕ) (xm : x ∈ V) : 1 < x := (ced_spec D (C.1 xm)).1.one_lt
  have one : chrL false = 1 := by norm_num [chrL, chrNum]
  let L := arn_terminals V
  let U := V \ L
  have leaves : L ⊆ V := filter_subset _ _
  have inside : U ⊆ V := sdiff_subset
  obtain ⟨f, inj, spec⟩ := chr_injection D C.1
  have cover : U.image f ⊆ V := by
    intro x xm
    obtain ⟨p, pm, rfl⟩ := mem_image.mp xm
    exact (spec p pm).1
  have boost : (∏ p ∈ U, clvBoost q K (f p)) ≤ ∏ x ∈ V, clvBoost q K x := by
    rw [←prod_image inj]
    exact prod_le_prod_of_subset_of_one_le cover
      (fun _ h => zero_le_one.trans (clv_boost q lo (pr _ (cover h))))
      (fun _ h _ => clv_boost q lo (pr _ h))
  have pair : 1 ≤ (∏ p ∈ U, chrY false p) * (∏ x ∈ V, clvBoost q K x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left boost
      (prod_nonneg (fun _ h => (chr_y_pos false (pr _ (inside h))).le)))
    rw [←prod_mul_distrib]
    apply one_le_prod
    intro p pm
    obtain ⟨xm, dv, least⟩ := spec p pm
    by_cases eq : f p = q
    · rw [eq] at dv least ⊢
      obtain ⟨k, hit⟩ := dv
      exact clv_step (pr _ qm) lo (limit p (inside pm) k hit least) hit
    rw [clvBoost, if_neg eq]
    simpa only [chrFactor, one, one_pow, one_mul] using chr_step false D C (inside pm) xm dv least
  have split : (∏ p ∈ U, chrY false p)*(∏ x ∈ L, chrY false x) =
      ∏ x ∈ V, chrY false x := prod_sdiff leaves
  have lower : (∏ x ∈ L, chrY false x) ≤
      (∏ x ∈ V, chrY false x) * (∏ x ∈ V, clvBoost q K x) := by
    rw [←split, mul_right_comm]
    exact le_mul_of_one_le_left (prod_nonneg fun _ h => (chr_y_pos false (pr _ (leaves h))).le) pair
  have pos : 0 ≤ clvGain q K :=
    (div_pos (clv_positive (pr q qm) lo) (chr_pos false (pr q qm))).le
  apply (mul_le_mul_of_nonneg_left lower pos).trans
  rw [mul_left_comm, clv_exchange (pr q qm) lo qm, ←prod_mul_distrib]
  apply le_of_eq
  unfold arnRatio
  apply prod_congr rfl
  intro x xm
  simpa only [chrFactor, one, one_pow, one_mul] using chr_cancel false (pr x xm)

#print axioms clv_positive
#print axioms clv_boost
#print axioms clv_step
#print axioms clv_exchange
#print axioms clv_weight

end FiveSeedForest
