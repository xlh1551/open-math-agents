import AcrocliniumRadius

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem acr_room (ml : 3≤m) (gap : r=m*(p-1)+t) (tt : t=2*k+1)
    (dd : D=2^k) (hh : H=2^((u+1)/2)) (test : AcrTest m t k r Z C u c) :
    m<r ∧ 2*D^2*H≤p ∧ r≤(m+1)*p := by
  have dp : 1≤D := by rw [dd];exact Nat.one_le_pow _ _ (by decide)
  have hp : 1≤H := by rw [hh];exact Nat.one_le_pow _ _ (by decide)
  obtain ⟨hc,hit⟩ := test
  rw [←dd,←hh] at hit
  have large := acr_limit (D:=D) ml hp (Nat.le_add_left _ _)
    (acr_factor dp hh hc) hit
  rw [mul_assoc 4] at large
  have aux : r≤m*p+t := gap.le.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left m (Nat.sub_le p 1)) _)
  have bound : t≤D^2*H := (acr_t tt dd).trans (Nat.le_mul_of_pos_right _ hp)
  have mp : 0 < m := by omega
  have hd : 0 < D^2*H := by positivity
  have low := Nat.le_mul_of_pos_left (D^2*H) mp
  have strong : 2*D^2*H≤p := by
    apply Nat.le_of_mul_le_mul_left _ mp
    rw [mul_assoc 2,mul_left_comm m 2]
    omega
  have mlow := Nat.le_mul_of_pos_right m hd
  rw [add_mul,one_mul]
  rw [mul_assoc 2] at strong
  exact ⟨by omega,by rw [mul_assoc];exact strong,by omega⟩

#print axioms acr_room

end FiveSeedForest
