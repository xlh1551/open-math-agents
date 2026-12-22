import NettleRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable (F : NettleForest)

theorem nettle_seven (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (hp : p∈F.nodes) : 7≤p := by
  obtain ⟨eq,big,_⟩ := nettle_leaf F (nettle_least F mm least)
  have := Nat.pow_le_pow_right (by decide : 0<2) big
  have := least p hp
  omega

theorem nettle_charge (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p) :
    3*(∑p∈F.nodes,nettleWeight p)≤7*(∑p∈F.leaves,nettleWeight p) := by
  have wt : ∀p : ℕ,0≤nettleWeight p := fun p => by unfold nettleWeight;positivity
  have aux (p : ℕ) (hp : p∈F.nodes) :
      7*nettleWeight p≤7*(if F.kids p=∅ then nettleWeight p else 0)+
        4*(∑x∈F.kids p,nettleWeight x) := by
    rcases (F.kids p).eq_empty_or_nonempty with nil|⟨x,hx⟩
    · simp [nil]
    rw [if_neg (nonempty_iff_ne_empty.mp ⟨x,hx⟩),mul_zero,zero_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (single_le_sum (f:=nettleWeight) (fun i _ => wt i) hx) (by norm_num : (0:ℚ)≤4))
    have low : (7:ℚ)≤x := by exact_mod_cast nettle_seven F mm least (F.inside p hp hx)
    have high : 2*(x:ℚ)≤p+1 := by exact_mod_cast nettle_child F hp hx
    unfold nettleWeight
    field_simp
    linarith
  have all := sum_le_sum aux
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←sum_filter,←sum_biUnion F.disjoint] at all
  have bound := sum_le_sum_of_subset_of_nonneg (nettle_inside F) (fun p _ _ => wt p)
  unfold NettleForest.leaves
  linarith only [all,bound]

theorem nettle_geometric (V : Finset ℕ) (sub : V⊆F.leaves)
    (low : ∀p∈V,h≤F.cost p) :
    3*(2:ℚ)^h*(∑p∈V,nettleWeight p)<4 := by
  induction V using Finset.strongInductionOn generalizing h with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with nil|ne
    · simp [nil]
    let m := V.min' ne
    have mm : m∈V := min'_mem V ne
    obtain ⟨eq,_,odd⟩ := nettle_leaf F (sub mm)
    have next (p : ℕ) (hp : p∈V.erase m) : F.cost m+2≤F.cost p := by
      obtain ⟨nm,pm⟩ := mem_erase.mp hp
      obtain ⟨pe,_,po⟩ := nettle_leaf F (sub pm)
      have lt : F.cost m<F.cost p := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
        have le : m≤p := min'_le V p pm
        omega
      have := Nat.odd_iff.mp odd
      have := Nat.odd_iff.mp po
      omega
    have tail := ih (V.erase m) (erase_ssubset mm) ((erase_subset _ _).trans sub) next
    have root : (2:ℚ)^F.cost m*nettleWeight m=1 := by
      have cast : (m:ℚ)+1=2^F.cost m := by exact_mod_cast eq
      unfold nettleWeight
      rw [←cast]
      field_simp
    have le : (2:ℚ)^h≤2^F.cost m := pow_le_pow_right₀ (by norm_num) (low m mm)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℚ)≤3))
      (sum_nonneg (s:=V) (f:=nettleWeight) (fun p _ => by unfold nettleWeight;positivity))) _
    rw [←add_sum_erase _ _ mm]
    rw [pow_add] at tail
    linarith only [root,tail]

#print axioms nettle_seven
#print axioms nettle_charge
#print axioms nettle_geometric

end FiveSeedForest
