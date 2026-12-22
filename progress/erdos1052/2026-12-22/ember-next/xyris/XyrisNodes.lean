import XyrisSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xyris_nodes (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (pm : p∈F.nodes) (lt : p≤2^j) (near : 2^j<2*p) :
    xyrisBits (2^j-p)≤(F.nodes.filter fun x => x≤p).card := by
  induction p using Nat.strong_induction_on generalizing j with
  | h p ih =>
    by_cases eq : p=2^j
    · rw [eq,Nat.sub_self,xyris_zero];exact Nat.zero_le _
    obtain ⟨v,x,step,small,child⟩ := nettle_step F path pm
    have xp : 0<x := by by_contra! h;rw [show x=0 by omega,mul_zero] at step;omega
    have le : v≤j := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_mul_of_pos_right _ xp).trans (show 2^v*x≤2^j by omega))
    have pow : 2^v*2^(j-v)=2^j := by rw [←pow_add,Nat.add_sub_of_le le]
    have xl : x≤2^(j-v) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0<2^v)
      omega
    have xn : 2^(j-v)<2*x := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^v))
      rw [mul_left_comm (2^v) 2]
      omega
    have shift : 2^j-p=2^v*(2^(j-v)-x)+1 := by rw [Nat.mul_sub];omega
    rw [shift]
    apply (xyris_succ _).trans
    rw [xyris_pow]
    have mem : p∈F.nodes.filter fun y => y≤p := mem_filter.mpr ⟨pm,le_rfl⟩
    rcases child with rfl|xm
    · rw [show 2^(j-v)-1=0 by omega,xyris_zero]
      exact card_pos.mpr ⟨_,mem⟩
    have sub : (F.nodes.filter fun y => y≤x) ⊂ (F.nodes.filter fun y => y≤p) := by
      refine ⟨fun y hy => ?_,fun h => small.not_ge (mem_filter.mp (h mem)).2⟩
      obtain ⟨ym,yl⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨ym,by omega⟩
    exact lt_of_le_of_lt (ih x small xm xl xn) (card_lt_card sub)

theorem xyris_deficit (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (single : ∀p∈F.leaves,p=m) : xyrisBits (2^F.width-F.value)≤F.nodes.card := by
  obtain ⟨dm,path⟩ := nettle_path F mm single (nettle_value_large F mm least)
  obtain ⟨_,_,low,_,near⟩ := nettle_interval F mm least rfl rfl rfl
  have lt : F.value≤2^F.width := by have := (show 0<2^(F.width-F.cost m) by positivity);omega
  exact (xyris_nodes F path dm lt near).trans (card_le_card (filter_subset _ _))

#print axioms xyris_nodes
#print axioms xyris_deficit

end FiveSeedForest
