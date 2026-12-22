import PrimroseFull

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {ξ δ : ℤ} {J : ℕ}

theorem primrose_limit {S : Finset ℕ} (bad : PoppyBad e d)
    (legal : Ivy (d-1)) (H : Osmanthus D G T l)
    (cop : D.Coprime ξ.natAbs) (inv : (D:ℤ)*d ≡ ξ [ZMOD 2^J])
    (sz : ξ.natAbs<2^a) (tm : T≤2^m)
    (words : ∀ i : ℕ, (d-1)/2^i%2^m∈S) :
    J<a+l*max 49 S.card+m+3 := by
  have dp := (quill_facts bad).1.pos
  have gd : G∣D := ⟨T,H.shape⟩
  have big := H.large.trans_le (Nat.le_of_dvd H.odd.pos (show T∣D by
    rw [H.shape];exact dvd_mul_left _ _))
  by_contra! room
  by_cases small : T≤7
  · obtain ⟨z,st⟩ := primrose_choose big dp cop inv sz (by omega)
    have lo := Nat.mul_le_mul_left l (le_max_left 49 S.card)
    rw [mul_comm l 49] at lo
    have := primrose_small bad H st small
    omega
  have le := Nat.mul_le_mul_left l (le_max_right 49 S.card)
  have bd : D≤G*2^m := by rw [H.shape];exact Nat.mul_le_mul_left _ tm
  have few := primrose_count H.odd big dp cop inv sz gd H.base bd (primrose_order H)
    words (by omega)
  have := Nat.mul_le_mul_left l few
  have no := primrose_full legal H big dp cop inv sz (by omega)
  omega

#print axioms primrose_limit

end FiveSeedForest
