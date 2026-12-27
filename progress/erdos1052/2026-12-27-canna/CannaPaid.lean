import CannaFree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n b E d i F j k t : ℕ} {S : Finset ℕ}

theorem cnn_paid (D : Data n S) (pos : 0 < F) (clean : ∀ s ∈ insert 2 S, ¬s ∣ F)
    (cap : F*shiftProduct (forest (ordinary n S) F) ∣ 2*n) (no : ¬3 ∣ F)
    (base : 5 ≤ t) (odd : Odd t)
    (window : (1 < (F:ℚ)/2^k ∧ (F:ℚ)/2^k ≤ 1+2/(2:ℚ)^t) ∨
      (1-1/(2:ℚ)^t < (F:ℚ)/2^k ∧ (F:ℚ)/2^k < 1-16/(21*(2:ℚ)^t))) :
    0 < oddCost S (forest (ordinary n S) F) := by
  rcases window with ⟨lo, hi⟩|⟨lo, hi⟩
  · have big : (32:ℚ) ≤ 2^t := by
      exact_mod_cast (show 32 ≤ (2:ℕ)^t from Nat.pow_le_pow_right (by decide : 0<2) base)
    have small := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 2)
      (by norm_num : (0:ℚ) < 32) big
    have gap := (lt_div_iff₀ (by positivity)).mp lo
    have limit := (div_le_iff₀ (by positivity : 0 < (2:ℚ)^k)).mp
      (show (F:ℚ)/2^k ≤ 9/8 by linarith only [hi, small])
    apply bto_paid (k:=k) D clean cap no
    · exact_mod_cast (show (2:ℚ)^k < F by linarith only [gap])
    exact_mod_cast (show 8*(F:ℚ) ≤ 9*2^k by linarith only [limit])
  exact cnn_free D pos clean cap no (by omega) odd lo hi

theorem cnn_window (D : Data n S) (seed : ArnSeed n S (b*E))
    (hi : cltCut d ≤ b) (div : i ∣ E) :
    ∃ t : ℕ, cltCut d ≤ t ∧ Odd t ∧
      ((1 < cngNorm b E i ∧ cngNorm b E i ≤ 1+2/(2:ℚ)^t) ∨
       (1-1/(2:ℚ)^t < cngNorm b E i ∧ cngNorm b E i < 1-16/(21*(2:ℚ)^t))) := by
  have big : 5 ≤ b := by unfold cltCut at hi; omega
  obtain ⟨h, _, oh, bounds⟩ := cdy_complete seed.odd
    (aph_squarefree D seed.base seed.odd.pos) div big
  exact ⟨b*h, hi.trans (Nat.le_mul_of_pos_right _ oh.pos),
    (seed.odd.of_dvd_nat (dvd_mul_right b E)).mul oh, bounds⟩

#print axioms cnn_paid
#print axioms cnn_window

end FiveSeedForest
