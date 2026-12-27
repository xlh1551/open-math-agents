import CandytuftWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




theorem cdy_complete {b E i : ℕ} (odd : Odd (b*E))
    (sq : Squarefree (2^(b*E)+1)) (div : i ∣ E) (big : 5 ≤ b) :
    ∃ h : ℕ, h ∣ i ∧ Odd h ∧
      let Y := (2:ℚ)^(b*h)
      let Q := cngNorm b E i
      (1 < Q ∧ Q ≤ 1+2/Y) ∨ (1-1/Y < Q ∧ Q < 1-16/(21*Y)) := by
  obtain ⟨h, dh, oh, R, rp, up, down, sign⟩ := cdy_factor odd sq div (by omega)
  have hi : 5 ≤ b*h := big.trans (Nat.le_mul_of_pos_right _ oh.pos)
  have large : (32:ℚ) ≤ 2^(b*h) := by
    rw [show (32:ℚ) = 2^5 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hi
  obtain ⟨plus,minus⟩ := cdy_window large rp up down
  refine ⟨h,dh,oh,?_⟩
  dsimp only
  rcases sign with eq|eq
  · rw [eq]
    exact Or.inl plus
  · rw [eq]
    exact Or.inr minus

#print axioms cdy_complete

end FiveSeedForest
