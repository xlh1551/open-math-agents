import SaponariaLine

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spn_ceiling (ub : p+1≤4*B+2*(r+1))
    (small : (r+1)^2≤2*(4*B)) (hi : 16*B*n<(p+1)^2) :
    n≤B+r+2 := by
  suffices n<B+r+3 by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=16*B)
  apply lt_of_lt_of_le hi
  apply le_trans (Nat.pow_le_pow_left ub 2)
  nlinarith only [small]

theorem spn_cap (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (head : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (start : 2≤ i) (ak : a≤ i-1) (narrow : i≤2*a+3) (deep : i≤m) :
    jsnBottom q m i+pavC d (i-1)+1≤3*2^(i-2)+2 := by
  have fit := deep.trans (nym_data bad H).2.1
  have big := H.deep
  have suc : i-1+1=i := by omega
  have two : 2^(i-1)=2*2^(i-2) := by rw [←pow_succ',show i-2+1=i-1 by omega]
  have four : 2^i=4*2^(i-2) := by
    calc
      2^i = 2^(i-1+1) := by rw [suc]
      _ = 4*2^(i-2) := by rw [pow_succ',two];ring
  obtain ⟨r,eq,small⟩ := spn_above (D:=2^bayWidth d-d) (l:=bayWidth d-bayHeight d) head ak (by omega)
  change jsnTop d (bayWidth d) (bayHeight d) (i-1)=2^(i-1)+r at eq
  have sq : (r+1)^2≤2*(4*2^(i-2)) := by
    rw [←four,←pow_succ']
    apply (Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 2).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨b,bb,bit⟩ := jsn_child (y:=2^bayWidth d-d) (suc.le.trans fit)
  change jsnTop d (bayWidth d) (bayHeight d) (i-1+1)=
    2*jsnTop d (bayWidth d) (bayHeight d) (i-1)+b at bit
  rw [suc] at bit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
  obtain ⟨lo,hi⟩ := jsn_band H.band start fit deep (by omega)
    (rfl : jsnTop d (bayWidth d) (bayHeight d) i=_) (rfl : jsnBottom q m i=_)
  have shift : 2^(i+2)=16*2^(i-2) := by rw [pow_add,four];ring
  rw [shift] at lo hi
  have pair := spn_ceiling (r:=r) (by omega) sq hi
  have prev := pav_sum bad H (show i-1≤m by omega)
  rw [suc] at prev
  omega

#print axioms spn_ceiling
#print axioms spn_cap

end FiveSeedForest
