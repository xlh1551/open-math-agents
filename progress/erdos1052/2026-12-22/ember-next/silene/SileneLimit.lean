import SileneSweep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem silene_limit (bad : PoppyBad e d)
    (legal : Ivy (d-1)) (H : Osmanthus D G T l) (sq : D∣(2^l-1)^2)
    (cop : D.Coprime ξ.natAbs) (inv : (D:ℤ)*d ≡ ξ [ZMOD 2^J])
    (sz : ξ.natAbs<2^a) : J<a+226*l+3 := by
  have dp := (quill_facts bad).1.pos
  have big := H.large.trans_le (Nat.le_of_dvd H.odd.pos (show T∣D by
    rw [H.shape];exact dvd_mul_left _ _))
  by_contra! room
  by_cases small : T≤7
  · obtain ⟨z,st⟩ := primrose_choose big dp cop inv sz (by omega)
    have := primrose_small bad H st small
    omega
  by_cases mid : T≤16
  · have le := Nat.mul_le_mul_left l mid
    have := primrose_full legal H big dp cop inv sz (by omega)
    omega
  have ex : ∀ i : ℕ, ∃ z : ℕ, i≤224 → Primrose D d J ξ (a+l*i) z := by
    intro i
    by_cases it : i≤224
    · have := Nat.mul_le_mul_left l it
      obtain ⟨z,hz⟩ := primrose_choose (i:=a+l*i) big dp cop inv
        (sz.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (it h).elim⟩
  choose f hf using ex
  apply silene_sweep legal H.odd H.pos sq room hf
  intro i ip it eq
  have at_i := hf i (by omega)
  rw [eq] at at_i
  exact primrose_separate H.odd (primrose_order H) (hf 0 (by decide)) at_i ip (by omega)

#print axioms silene_limit

end FiveSeedForest
