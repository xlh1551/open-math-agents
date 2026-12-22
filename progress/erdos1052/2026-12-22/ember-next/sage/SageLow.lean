import SageHigh

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sage_low (H : NettleUpper e d f a c h q)
    (odd : Odd e) (res : d%3=1)
    (high : h=3) (wide : 2*h+2≤c) :
    (2*h-3)^2<a*c := by
  have df := H.df
  have split := H.split
  have fp : 3≤f := ((rose_parity ((mul_comm f d).trans df) (by omega)).resolve_right
    (by have := H.other;omega)).2
  have ap : 1≤a := by
    by_contra! zero
    rw [show e=c by omega] at df
    have := Nat.mul_le_mul_left d fp
    have := H.near
    have := H.big
    omega
  by_contra! small
  rw [high] at small
  have lim : a*c≤9 := small
  have : a=1 := by nlinarith
  rw [this,one_mul] at lim
  obtain ⟨s,hs⟩ := odd
  have e9 : e=9 := by omega
  have c8 : c=8 := by omega
  rw [e9] at df
  have lo := H.near
  rw [c8] at lo
  have top : f≤3 := by nlinarith [show 128<d by omega]
  rw [show f=3 by omega] at df
  omega

theorem sage_wide (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (pm : p∈F.leaves) (ne : p≠m) : 2*F.cost m+2≤F.width := by
  obtain ⟨me,_,i,hi⟩ := nettle_leaf F (nettle_least F mm least)
  obtain ⟨pe,_,j,hj⟩ := nettle_leaf F pm
  have pn := (mem_filter.mp pm).1
  have sub : ({p,m} : Finset ℕ)⊆F.nodes := insert_subset pn (singleton_subset_iff.mpr mm)
  unfold NettleForest.width
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  rw [sum_pair ne]
  have gt : F.cost m<F.cost p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (by have := least p pn;omega)
  omega

#print axioms sage_low
#print axioms sage_wide

end FiveSeedForest
