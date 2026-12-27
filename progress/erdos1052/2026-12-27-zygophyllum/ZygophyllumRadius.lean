import ZygophyllumMagnitude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ZphScale (m C u c : ℕ) : Prop :=
  c=0 ∨ C=2^u ∧ 9≤u ∧ (c=5 ∨ c=6 ∧ 4∣m+1)

def ZphRadius (m r Z C u c : ℕ) : Prop :=
  ZphScale m C u c ∧
    (5+4*2^m)*(4*m*Z*max C (2^((u+1)/2)))^m < r*(2^c)^m

theorem zph_factor (hh : H=2^((u+1)/2)) (hc : ZphScale m C u c) :
    2^c*H≤4*max C H := by
  rcases hc with rfl|⟨rfl,high,hc⟩
  · rw [pow_zero,one_mul]
    have := le_max_right C H
    omega
  have cut : 2^c≤64 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show c≤6 by omega)
  have room : 16*H≤2^u := by
    rw [hh,show (16:ℕ)=2^4 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := le_max_left (2^u) H
  have := Nat.mul_le_mul_right H cut
  omega

theorem zph_room (ml : 3≤m) (zp : 1≤Z) (rm : r≤m*p)
    (hh : H=2^((u+1)/2)) (test : ZphRadius m r Z C u c) : 2*H≤p := by
  obtain ⟨hc,hit⟩ := test
  rw [←hh] at hit
  have scale : m*H*2^c≤4*m*Z*max C H := by
    calc
      _ = m*(2^c*H) := by ring
      _ ≤ m*(4*max C H) := Nat.mul_le_mul_left _ (zph_factor hh hc)
      _ = 4*m*max C H := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ zp)
  by_contra! short
  have rs : r≤2*(m*H) := by
    rw [mul_left_comm]
    exact rm.trans (Nat.mul_le_mul_left _ short.le)
  apply hit.not_ge
  calc
    _ ≤ (5+4*2^m)*(m*H)^m*(2^c)^m := by
      apply Nat.mul_le_mul_right
      exact rs.trans (Nat.mul_le_mul (by omega) (Nat.le_self_pow (by omega) _))
    _ = (5+4*2^m)*(m*H*2^c)^m := by rw [mul_pow (m*H),mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)

#print axioms zph_factor
#print axioms zph_room

end FiveSeedForest
