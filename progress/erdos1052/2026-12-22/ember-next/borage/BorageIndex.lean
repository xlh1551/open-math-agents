import BorageSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem borage_index (H : Aconite D Y p w u v t n z)
    (shape : t+1=2^k*c) (co : c%2=1) :
    k=v-1 ∨ (k<v-1 ∧ k%4=0) := by
  obtain ⟨S,leg,md⟩ := borage_s_low H
  have vp := H.vp
  have vr := H.vr
  have sum : S+1 ≡ 2^k*c+2^(v-1) [MOD 2^v] := by
    rw [←shape,add_right_comm t]
    exact md.add_right _
  rcases lt_trichotomy k (v-1) with small|eq|big
  · right
    refine ⟨small,aconite_ones leg ?_⟩
    have z := borage_zero small
    have low := sum.of_dvd (pow_dvd_pow 2 (show k+1≤v by omega))
    have aux := (borage_low co).add z
    rw [add_zero] at aux
    exact low.trans aux
  · exact Or.inl eq
  have drop := (borage_zero big).mul_right c
  rw [zero_mul] at drop
  have bad : (v-1)%4=0 := by
    apply aconite_ones leg
    have hit := drop.add_right (2^(v-1))
    rw [zero_add] at hit
    rw [Nat.sub_add_cancel (by omega : 1≤v)] at hit ⊢
    exact sum.trans hit
  omega

theorem borage_link (H : Aconite D Y p w u v t n z)
    (shape : t+1=2^k*c) (co : c%2=1) (ku : k≠u-v) :
    min (u-v) k%4=0 := by
  obtain ⟨X,_,ix,md⟩ := borage_x H
  have vu := borage_order H
  have vp := H.vp
  have r := (md.add_right 1).of_dvd (pow_dvd_pow 2 (show min (u-v) k+1≤u by omega))
  rw [shape,add_right_comm] at r
  exact aconite_ones ix (borage_difference ku.symm co _ rfl r)

#print axioms borage_index
#print axioms borage_link

end FiveSeedForest
