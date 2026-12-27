import CandytuftRadical

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- Removing the least index j leaves a product starting at j+1 or later.
theorem cdy_step {b : ℕ} (big : 2 ≤ b) (j : ℕ) :
    cngCorr b j * (1 + 4/(2:ℚ)^(b*(j+1))) ≤ 1 + 4/(2:ℚ)^(b*j) := by
  have four : (4:ℚ) ≤ 2^b := by
    have le := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) big
    norm_num at le
    exact le
  have bound : 4/(2:ℚ)^(b*(j+1)) ≤ 1/(2:ℚ)^(b*j) := by
    rw [Nat.mul_succ, pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      mul_comm (4:ℚ)]
    exact mul_le_mul_of_nonneg_left four (by positivity)
  have unit : 1/(2:ℚ)^(b*j) ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have pos : 0 ≤ 1/(2:ℚ)^(b*j) := by positivity
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℚ)) bound)
    (cng_corr_pos b j).le)
  unfold cngCorr
  rw [show 4/(2:ℚ)^(b*j) = 4*(1/(2:ℚ)^(b*j)) by ring]
  nlinarith only [pos, mul_le_mul_of_nonneg_left unit pos]

theorem cdy_tail {i b t : ℕ} (big : 2 ≤ b)
    (T : Finset (ℕ × ℕ)) (sub : T ⊆ cdyTerms i) (low : ∀ x ∈ T, t ≤ x.2) :
    (∏ x ∈ T, cngCorr b x.2) ≤ 1 + 4/(2:ℚ)^(b*t) := by
  induction T using Finset.strongInductionOn generalizing t with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with nil|ne
    · rw [nil, prod_empty]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨m, mm, least⟩ := T.exists_min_image Prod.snd ne
    have next : ∀ x ∈ T.erase m, m.2+1 ≤ x.2 := by
      intro x hx
      obtain ⟨neq, xm⟩ := mem_erase.mp hx
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (least x xm)
        (fun eq => neq (cdy_unique (sub xm) (sub mm) eq.symm)))
    have tail := ih (T.erase m) (erase_ssubset mm) ((erase_subset _ _).trans sub) next
    have power : (2:ℚ)^(b*t) ≤ 2^(b*m.2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left b (low m mm))
    rw [←mul_prod_erase _ _ mm]
    exact (mul_le_mul_of_nonneg_left tail (cng_corr_pos b m.2).le).trans
      ((cdy_step big m.2).trans (add_le_add le_rfl
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) power)))

#print axioms cdy_step
#print axioms cdy_tail

end FiveSeedForest
