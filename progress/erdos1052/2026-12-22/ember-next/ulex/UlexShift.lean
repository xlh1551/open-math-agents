import SageForest
import ThymeBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable (F : NettleForest)

theorem ulex_balance (big : 1<F.value) :
    (2:ℚ)^F.width * (∏p∈F.leaves,(1-2*nettleWeight p))≤((F.value-1:ℕ):ℚ) := by
  have h := prod_le_prod (s:=F.nodes) (fun p hp => ?_) (fun p hp => sage_local F hp)
  · rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,←prod_biUnion F.disjoint,
      ←prod_filter] at h
    have rest := nettle_inside F
    have ppos : 0<∏x∈F.nodes.biUnion F.kids,((x-1:ℕ):ℚ) := by
      apply prod_pos
      intro x hx
      have := F.large x (rest hx)
      exact_mod_cast (show 0<x-1 by omega)
    rw [←prod_sdiff rest (f:=fun x => ((x-1:ℕ):ℚ))] at h
    unfold NettleForest.width NettleForest.leaves
    apply (le_of_mul_le_mul_right h ppos).trans
    have ne : F.roots.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro nil
      simp [NettleForest.value,nil] at big
    have cmp : (∏p∈F.roots,(p-1))<F.value := by
      unfold NettleForest.value
      apply prod_lt_prod_of_nonempty _ _ ne
      · intro x hx
        have := F.large x (mem_sdiff.mp hx).1
        omega
      intro x hx
      have := F.large x (mem_sdiff.mp hx).1
      omega
    have sub : (∏p∈F.roots,(p-1))≤F.value-1 := by omega
    exact_mod_cast sub
  apply mul_nonneg _ (prod_nonneg (fun i _ => by positivity))
  apply mul_nonneg (by positivity)
  split
  · exact sage_weight (F.large p hp)
  exact zero_le_one

theorem ulex_deficit (big : 1<F.value) (lt : F.value<2^F.width) :
    ((2^F.width-F.value+1:ℕ):ℚ) ≤ 2*(2:ℚ)^F.width*(∑p∈F.leaves,nettleWeight p) := by
  have cmp := (mul_le_mul_of_nonneg_left
    (sage_union F F.leaves (filter_subset _ _)) (by positivity : 0≤(2:ℚ)^F.width)).trans
      (ulex_balance F big)
  rw [Nat.cast_sub (show 1≤F.value by omega),Nat.cast_one] at cmp
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub lt.le,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [cmp]

theorem ulex_cap (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p) :
    3*(2^F.width-F.value+1)*2^F.cost m < 8*2^F.width := by
  obtain ⟨eq,_,_⟩ := nettle_leaf F (nettle_least F mm least)
  have low := (nettle_interval F mm least rfl rfl rfl).2.2.1
  have lt : F.value<2^F.width := by have := (show 0<2^(F.width-F.cost m) by positivity);omega
  have all (p : ℕ) (hp : p∈F.leaves) : F.cost m≤F.cost p := by
    obtain ⟨pe,_⟩ := nettle_leaf F hp
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    have := least p (mem_filter.mp hp).1
    omega
  have gr := nettle_geometric F F.leaves (Subset.refl _) all
  have l := mul_le_mul_of_nonneg_right (ulex_deficit F (nettle_value_large F mm least) lt) (by positivity : 0≤(2:ℚ)^F.cost m)
  have r := mul_lt_mul_of_pos_right gr (by positivity : 0<(2:ℚ)^F.width)
  have cmp : 3*((2^F.width-F.value+1:ℕ):ℚ)*(2:ℚ)^F.cost m<8*(2:ℚ)^F.width := by
    linarith only [l,r]
  exact_mod_cast cmp

#print axioms ulex_balance
#print axioms ulex_deficit
#print axioms ulex_cap

end FiveSeedForest
