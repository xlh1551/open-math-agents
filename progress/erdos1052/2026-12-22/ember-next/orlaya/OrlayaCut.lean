import OrlayaBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem or_cut (split : j=L+h) (large : 2≤h) (sum : d+D=2^j)
    (high : D<2*2^L) (near : 2^a*(2*2^L-D)<2^L) (fit : a≤L) (le : i≤a) :
    (d-1)/2^(L-i)=2^i*(2^h-2) := by
  have cut : 2^(L-i)*2^i=2^L := by rw [←pow_add,Nat.sub_add_cancel (by omega : i≤L)]
  have bd : 2*2^L-D<2^(L-i) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^i))
    rw [cut,mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) le)).trans_lt near
  have core : 2^L*(2^h-2)+2*2^L=2^j := by
    have h2 : 2≤2^h := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤h by omega)
    rw [mul_comm 2,←mul_add,Nat.sub_add_cancel h2,←pow_add,split]
  have eq : d-1=(2*2^L-D-1)+2^(L-i)*(2^i*(2^h-2)) := by
    rw [←mul_assoc,cut]
    omega
  rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega : 2*2^L-D-1<2^(L-i)),
    zero_add]

theorem or_odd (large : 2≤h) (i : ℕ) :
    1<2^i*(2^h-2)+1 ∧ ¬2∣2^i*(2^h-2)+1 := by
  have high : 4≤2^h := Nat.pow_le_pow_right (by decide : 0<2) large
  have pos : 0<2^i*(2^h-2) := Nat.mul_pos (by positivity) (by omega)
  have dv := dvd_pow_self 2 (by omega : h≠0)
  have even := dvd_mul_of_dvd_right (by omega : 2∣2^h-2) (2^i)
  omega

#print axioms or_cut
#print axioms or_odd

end FiveSeedForest
