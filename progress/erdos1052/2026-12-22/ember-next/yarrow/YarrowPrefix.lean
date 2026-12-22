import XyrisForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yarrow_root (F : NettleForest) (mm : m∈F.nodes)
    (single : ∀x∈F.leaves,x=m) (pm : p∈F.roots) : p=F.value := by
  have lo : ∀x∈F.nodes,1≤(F.kids x).card + if x=m then 1 else 0 := by
    intro x xm
    by_cases eq : x=m
    · simp [eq]
    have np : (F.kids x).card≠0 := fun h =>
      eq (single x (mem_filter.mpr ⟨xm,card_eq_zero.mp h⟩))
    rw [if_neg eq]
    omega
  have le := sum_le_sum lo
  simp only [sum_add_distrib,sum_ite_eq',if_pos mm,sum_const,smul_eq_mul,mul_one] at le
  have := nettle_count F
  have pos := card_pos.mpr ⟨_,pm⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp (show F.roots.card=1 by omega)
  simpa only [NettleForest.value,hx,prod_singleton,mem_singleton] using pm

theorem yarrow_parent (F : NettleForest) (path : ∀x∈F.nodes,(F.kids x).card≤1)
    (pm : p∈F.nodes) (child : x∈F.kids p) : p+1=2^F.cost p*x := by
  obtain ⟨z,hz⟩ := card_eq_one.mp (le_antisymm (path p pm) (card_pos.mpr ⟨_,child⟩))
  have eq := F.expand p pm
  rw [hz,prod_singleton] at eq
  rw [hz,mem_singleton] at child
  rwa [child]

theorem yarrow_prefix (F : NettleForest) (mm : m∈F.nodes)
    (single : ∀x∈F.leaves,x=m) (path : ∀x∈F.nodes,(F.kids x).card≤1)
    {p : ℕ} (pm : p∈F.nodes) :
    ∃a L : ℕ,F.value+L=2^a*p ∧ L<2^a ∧
      xyrisBits L≤(F.nodes.filter fun r => p<r).card := by
  by_cases top : p∈F.roots
  · exact ⟨0,0,by simp [yarrow_root F mm single top],by decide,by rw [xyris_zero];omega⟩
  obtain ⟨z,zm,kid⟩ := mem_biUnion.mp (show p∈F.nodes.biUnion F.kids from
    by_contra fun no => top (mem_sdiff.mpr ⟨pm,no⟩))
  have pz := nettle_decrease F zm kid
  obtain ⟨a,L,eq,lt,bits⟩ := yarrow_prefix F mm single path zm
  have step := yarrow_parent F path zm kid
  have pow := Nat.pow_le_pow_right (by decide : 0<2)
    (show a+1≤a+F.cost z by have := F.positive z zm;omega)
  rw [pow_succ] at pow
  refine ⟨a+F.cost z,L+2^a,?_,by omega,?_⟩
  · rw [←add_assoc,eq,pow_add,mul_assoc,←step,mul_add,mul_one]
  have sub : (F.nodes.filter fun r => z<r) ⊂ (F.nodes.filter fun r => p<r) := by
    refine ⟨fun y hy => ?_,fun h => ?_⟩
    · obtain ⟨ym,yl⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨ym,by omega⟩
    exact (lt_irrefl z) (mem_filter.mp (h (mem_filter.mpr ⟨zm,pz⟩))).2
  have one : xyrisBits (2^a)≤1 := by
    simpa only [mul_one] using
      (show xyrisBits (2^a*1)≤1 by rw [xyris_pow];exact xyris_upper (k:=1) (by decide))
  have := card_lt_card sub
  have := xyris_add L (2^a)
  omega
termination_by F.nodes.sup id-p
decreasing_by
  have le : z≤F.nodes.sup id := le_sup (f:=id) zm
  omega

#print axioms yarrow_root
#print axioms yarrow_parent
#print axioms yarrow_prefix

end FiveSeedForest
