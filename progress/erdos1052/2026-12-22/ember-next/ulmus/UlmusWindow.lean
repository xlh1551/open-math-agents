import UlmusCarry

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem ulmus_window (odd : Odd Q) (pp : p.Prime) (pq : p∣Q)
    (dp : 0<d) (w n : ℕ)
    (unit : ¬(p:ℤ)∣ulmusCoeff α (β*Q) γ n)
    (quad : ((Q:ℤ)+α*2^w+β*(2^w)^2)*d ≡ 1+γ*(2^w)^2*(d:ℤ)^2 [ZMOD ((2:ℤ)^w)^(n+1)]) :
    ∃ y : ℤ, ¬(p:ℤ)∣y ∧ y.natAbs≤ulmusSize Q n (ulmusCoeff α (β*Q) γ)+Q^(n+1) ∧
      ((Q^(n+1):ℕ):ℤ)*(((d-1)/2^(w*n):ℕ):ℤ) ≡ y [ZMOD (2:ℤ)^w] := by
  have pr : (p:ℤ)∣Q := by exact_mod_cast pq
  have px : ¬(p:ℤ)∣(2:ℤ)^w := by
    intro bad
    have h : p∣(2:ℕ)^w := by exact_mod_cast bad
    exact tarragon_odd odd pp pq ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      (pp.dvd_of_dvd_pow h))
  have no := ulmus_unit pp pr px n unit
  have high := ulmus_size Q (by positivity : 0<(2:ℕ)^w) n (ulmusCoeff α (β*Q) γ)
  push_cast at high
  rw [←pow_mul] at high
  have pd : p∣Q^(n+1) := pq.trans (dvd_pow_self _ (by omega))
  apply ulmus_shift (by positivity) dp pd no high
  push_cast
  rw [pow_mul]
  have hit := ulmus_expand odd w n quad
  rw [pow_succ ((2:ℤ)^w)] at hit
  exact hit

#print axioms ulmus_window

end FiveSeedForest
