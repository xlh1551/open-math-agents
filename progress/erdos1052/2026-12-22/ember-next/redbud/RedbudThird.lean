import QueenflowerMultiplier

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ ξ η : ℤ} {f : ℕ → ℤ}

theorem redbud_third (pp : p.Prime) (pq : p∣Q) (pn : ¬(p:ℤ)∣P)
    (pc : ¬(p:ℤ)∣γ) (β : ℤ) (np : 0<n)
    (prior : ∀ i<n, (Q:ℤ)^(i+1)∣(L:ℤ)*P*ulmusCoeff α (β*Q) γ i) :
    ∃ b : ℕ, n+1≤3*b ∧ ∃ x : ℕ, ¬p∣x ∧ Q^b∣L*x := by
  have pr : (p:ℤ)∣Q := by exact_mod_cast pq
  obtain ⟨i,lo,hi,no⟩ := ulmus_interval pp pr pc α β ((n-1)/2)
  have lt : i<n := by omega
  have high : n+1≤3*(i+1) := by omega
  let y := P*ulmusCoeff α (β*Q) γ i
  refine ⟨i+1,high,y.natAbs,?_,?_⟩
  · intro dv
    have hit : (p:ℤ)∣y := Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact dv)
    exact ((Nat.prime_iff_prime_int.mp pp).dvd_mul.mp hit).elim pn no
  have dv := prior i lt
  rw [mul_assoc] at dv
  have na := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at na
  exact na

#print axioms redbud_third

end FiveSeedForest
