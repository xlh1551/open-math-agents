import SalviaSweep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem salvia_limit (bad : PoppyBad e d)
    (legal : Ivy (d-1)) (H : Osmanthus D G T l) (cube : D∣(2^l-1)^3)
    (cop : D.Coprime ξ.natAbs) (inv : (D:ℤ)*d ≡ ξ [ZMOD 2^J])
    (sz : ξ.natAbs<2^a) : J<a+2^26*l+12 := by
  have dp := (quill_facts bad).1.pos
  have big := H.large.trans_le (Nat.le_of_dvd H.odd.pos (show T∣D by
    rw [H.shape];exact dvd_mul_left _ _))
  by_contra! room
  rw [show (2:ℕ)^26=67108864 by decide] at room
  have ex : ∀ i : ℕ, ∃ z : ℕ, i≤67092480+1 → Primrose D d J ξ (a+l*i) z := by
    intro i
    by_cases it : i≤67092480+1
    · have := Nat.mul_le_mul_left l it
      obtain ⟨z,hz⟩ := primrose_choose (i:=a+l*i) big dp cop inv
        (sz.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (it h).elim⟩
  choose f hf using ex
  exact salvia_sweep bad legal H cube cop inv sz room hf

#print axioms salvia_limit

end FiveSeedForest
