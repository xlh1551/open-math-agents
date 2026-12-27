import CandytuftTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

noncomputable def cdyTerm (b : ℕ) (x : ℕ × ℕ) : ℚ :=
  (cngCorr b x.2)^(ArithmeticFunction.moebius x.1 : ℤ)

theorem cdy_product {b E i : ℕ} (odd : Odd (b*E))
    (sq : Squarefree (2^(b*E)+1)) (div : i ∣ E) :
    (∏ x ∈ cdyTerms i, cdyTerm b x) = cngNorm b E i := by
  unfold cdyTerms cdyTerm
  refine Eq.trans (prod_filter_of_ne ?_) (cng_invert odd sq div)
  intro x _ ne zero
  exact ne (by rw [zero, zpow_zero])

theorem cdy_sign {i : ℕ} {x : ℕ × ℕ} (b : ℕ) (m : x ∈ cdyTerms i) :
    cdyTerm b x = cngCorr b x.2 ∨ cdyTerm b x = (cngCorr b x.2)⁻¹ := by
  unfold cdyTerm
  rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp (mem_filter.mp m).2 with h|h
  · left
    rw [h, zpow_one]
  · right
    rw [h, zpow_neg_one]

theorem cdy_both {i : ℕ} {x : ℕ × ℕ} (b : ℕ) (m : x ∈ cdyTerms i) :
    cdyTerm b x ≤ cngCorr b x.2 ∧ (cdyTerm b x)⁻¹ ≤ cngCorr b x.2 := by
  have one : 1 ≤ cngCorr b x.2 := by
    unfold cngCorr
    exact le_add_of_nonneg_right (by positivity)
  have inv := (inv_le_one_of_one_le₀ one).trans one
  rcases cdy_sign b m with h|h
  · rw [h]
    exact ⟨le_rfl, inv⟩
  · rw [h, inv_inv]
    exact ⟨inv, le_rfl⟩

theorem cdy_factor {b E i : ℕ} (odd : Odd (b*E))
    (sq : Squarefree (2^(b*E)+1)) (div : i ∣ E) (big : 2 ≤ b) :
    ∃ h : ℕ, h ∣ i ∧ Odd h ∧ ∃ R : ℚ,
      0 < R ∧ R ≤ 1 + 4/((2:ℚ)^(b*h))^3 ∧ R⁻¹ ≤ 1 + 4/((2:ℚ)^(b*h))^3 ∧
      (cngNorm b E i = cngCorr b h * R ∨ cngNorm b E i = (cngCorr b h)⁻¹ * R) := by
  have oi := odd.of_dvd_nat (div.trans (dvd_mul_left E b))
  obtain ⟨a, h, mem, dh, oh, gap⟩ := cdy_lead oi
  let T := (cdyTerms i).erase (a,h)
  let R := ∏ x ∈ T, cdyTerm b x
  have pos (x : ℕ × ℕ) : 0 < cdyTerm b x := zpow_pos (cng_corr_pos b x.2) _
  have sub : T ⊆ cdyTerms i := erase_subset _ _
  have tail := cdy_tail big T sub gap
  rw [show b*(3*h) = b*h*3 by ring, pow_mul] at tail
  refine ⟨h, dh, oh, R, prod_pos (fun x _ => pos x), ?_, ?_, ?_⟩
  · exact (prod_le_prod (fun x _ => (pos x).le)
      (fun _ m => (cdy_both b (sub m)).1)).trans tail
  · unfold R
    rw [←prod_inv_distrib]
    exact (prod_le_prod (fun x _ => (inv_pos.mpr (pos x)).le)
      (fun _ m => (cdy_both b (sub m)).2)).trans tail
  have eq := cdy_product odd sq div
  rw [←mul_prod_erase _ _ mem] at eq
  change cdyTerm b (a,h) * R = cngNorm b E i at eq
  rcases cdy_sign b mem with sig|sig
  · left
    rw [←eq, sig]
  · right
    rw [←eq, sig]

#print axioms cdy_product
#print axioms cdy_sign
#print axioms cdy_both
#print axioms cdy_factor

end FiveSeedForest
