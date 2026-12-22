import NettleHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable (F : NettleForest)

def NettleForest.leafSum := ∑p∈F.leaves,(F.cost p-1)

theorem peony_leaves (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (pm : p∈F.leaves) (ne : p≠m) :
    2*F.cost m≤F.leafSum ∧ ∃s : ℕ,2≤s ∧ s+F.leafSum=F.width ∧
      ∃Z : ℤ,Int.ModEq ((2^F.cost m:ℕ):ℤ) (F.value:ℤ) Z ∧ Z.natAbs<2^s := by
  have lm := nettle_least F mm least
  obtain ⟨me,high,mo⟩ := nettle_leaf F lm
  have sub : ({p,m} : Finset ℕ)⊆F.leaves :=
    insert_subset pm (singleton_subset_iff.mpr lm)
  have bound : 2*F.cost m≤F.leafSum := by
    unfold NettleForest.leafSum
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    rw [sum_pair ne]
    obtain ⟨pe,_,po⟩ := nettle_leaf F pm
    have gt : F.cost m<F.cost p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (by have := least p (mem_filter.mp pm).1;omega)
    obtain ⟨i,hi⟩ := mo
    obtain ⟨j,hj⟩ := po
    omega
  have deep : ∀x∈F.leaves,2^F.cost m∣x+1 := by
    intro x xm
    have xe := (nettle_leaf F xm).1
    rw [xe]
    apply pow_dvd_pow
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    have := least x (mem_filter.mp xm).1
    omega
  have lsub : F.leaves⊆F.nodes := filter_subset _ _
  have eq : F.leafSum+F.leaves.card=∑p∈F.leaves,F.cost p := by
    have id : (∑_p∈F.leaves,1)=F.leaves.card := by simp
    rw [NettleForest.leafSum,←id,←sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (F.positive x (lsub hx))
  have cost := nettle_split F lsub
  have cnt : 2≤∑x∈F.nodes,nettleCost F F.leaves x := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sub.trans lsub)
      (fun _ _ _ => Nat.zero_le _))
    simp [sum_pair ne,nettleCost,lm,pm]
  exact ⟨bound,_,cnt,by omega,nettle_forest F deep (nettle_value_large F mm least)⟩

#print axioms peony_leaves

end FiveSeedForest
