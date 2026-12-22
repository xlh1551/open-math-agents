import YamFourth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yam_one (H : Yam d j h m q) (wp : 4≤2^(m-2)) (val : q=2^(m-2)+1) : False := by
  let W := 2^(m-2)
  let v := 7+4*(m-2)
  have mp := H.high
  change 4≤W at wp
  have rp : 2^v=128*W^4 := by
    unfold v W
    rw [pow_add,mul_comm 4 (m-2),pow_mul]
    rfl
  have le : 16*W^2+5≤128*W^4+64*W^3+8*W := by
    nlinarith only [wp,Nat.pow_le_pow_right (by omega : 0<W) (by decide : 2≤4),Nat.zero_le (W^3)]
  obtain ⟨N,eq⟩ := Nat.exists_eq_add_of_le le
  have sum : N+16*W^2+5=128*W^4+64*W^3+8*W := by omega
  obtain ⟨lo,hi⟩ := yam_fourth wp sum
  change q=W+1 at val
  rw [←rp,←val] at lo hi
  have read := H.readMore v N (by unfold v;omega) lo hi
  rw [rp] at read
  have dv : 2∣W := dvd_pow_self _ (by
    intro z
    unfold W at wp
    rw [z,pow_zero] at wp
    omega)
  have tail : 16∣2^h*(128*W^4) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 16∣128) _) _
  apply iris_forbidden H.legal (j-h-v+1)
  rw [pow_succ,←Nat.div_div_eq_div_mul]
  omega

#print axioms yam_one

end FiveSeedForest
