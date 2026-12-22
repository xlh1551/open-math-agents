import FernSingle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_width (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (pm : p∈F.leaves) (ne : p≠m) : 2*F.cost m+2≤F.width := by
  obtain ⟨me,_,mo⟩ := nettle_leaf F (nettle_least F mm least)
  obtain ⟨pe,_,po⟩ := nettle_leaf F pm
  have gt : F.cost m<F.cost p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (by have := least p (mem_filter.mp pm).1;omega)
  have sub : ({p,m} : Finset ℕ)⊆F.nodes :=
    insert_subset (mem_filter.mp pm).1 (singleton_subset_iff.mpr mm)
  have cost : ∑x∈({p,m} : Finset ℕ),F.cost x ≤ F.width :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair ne] at cost
  have := Nat.odd_iff.mp mo
  have := Nat.odd_iff.mp po
  omega

theorem fern_pair_cap (H : NettleUpper e d f a j h q)
    (width : 2*h+2≤j) (large : 2*h≤e)
    (cap : 3*(2^j-d)*2^h<8*2^j) : q<16*2^(j-2*h) := by
  have split := H.split
  have ht := H.high
  have below := H.below
  have slim : 3*(2^j-d)<8*2^(j-h) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^h))
    rw [mul_assoc 8,←pow_add,Nat.sub_add_cancel H.hc]
    exact cap
  have low : 8*2^(j-h)≤2^j := by
    rw [show 8=2^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have le : 2^(j-a)≤(2^(j-h))^2 := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eq : (2^(j-h))^2=2^j*2^(j-2*h) := by
    rw [←pow_mul,←pow_add,show (j-h)*2=j+(j-2*h) by omega]
  have strong : 9*(d*q)<73*(2^(j-h))^2 := by
    rw [←H.first]
    nlinarith only [le,Nat.pow_lt_pow_left slim (by decide : (2:ℕ)≠0)]
  rw [eq] at strong
  have close := Nat.mul_le_mul_right q (show 2*2^j≤3*d by omega)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^j))
  nlinarith only [strong,close,Nat.zero_le (2^j*2^(j-2*h))]

#print axioms fern_width
#print axioms fern_pair_cap

end FiveSeedForest
