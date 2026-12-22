import DahliaCard

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dahlia_high_mem (le : k≤s+5) (bound : q<2^(s+5)) (read : q%2^k∈dahliaRes k) :
    q∈dahliaHigh s k := by
  have lt : q/2^k<2^(s+5-k) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<2^k)).mpr
    rw [←pow_add,Nat.sub_add_cancel le]
    exact bound
  exact mem_image.mpr ⟨(q/2^k,q%2^k),mem_product.mpr ⟨mem_range.mpr lt,read⟩,Nat.div_add_mod _ _⟩

theorem dahlia_extra_mem (size : 32≤M) (hi : e≤200*M) (ep : 0<e)
    (split : 2*c=e+u) (limit : q*2^(2*h)<2^(c+6))
    (high : 2^u<2*q) (fail : e+15<4*h+Nat.log 2 e)
    (read : Nat.log 2 M/2≤u → q%2^(Nat.log 2 M/2)∈dahliaRes (Nat.log 2 M/2)) :
    u<M ∧ q∈dahliaExtra M (Nat.log 2 M) := by
  have hp : 0<2^u := by positivity
  have qp : 0<q := by omega
  obtain ⟨lt,cap⟩ := rose_exp qp limit
  let r := c+6-2*h
  let s := Nat.log 2 M
  have lg : Nat.log 2 e≤s+8 := violet_log ep hi
  have ur : u≤r := by
    have : 2^u<2^(r+1) := by rw [pow_succ];change q<2^r at cap;omega
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp this)
  have rel : 2*r≤u+s+4 := by unfold r;omega
  have sm : 5*s<M := wattle_room size
  have le : r<M := by omega
  refine ⟨by omega,mem_filter.mpr ⟨mem_union.mpr ?_,cap.le.trans
    (Nat.pow_le_pow_right (by decide : 0<2) le.le)⟩⟩
  by_cases short : u<s/2
  · exact Or.inl (mem_range.mpr (cap.trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (show r≤3*s/4+3 by omega))))
  exact Or.inr (dahlia_high_mem (by omega : s/2≤s+5)
    (cap.trans_le (Nat.pow_le_pow_right (by decide) (show r≤s+5 by omega)))
    (read (by omega : s/2≤u)))

#print axioms dahlia_high_mem
#print axioms dahlia_extra_mem

end FiveSeedForest
