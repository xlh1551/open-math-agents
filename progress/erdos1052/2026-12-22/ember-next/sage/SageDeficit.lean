import SageShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable (F : NettleForest)

theorem sage_union (V : Finset ℕ) (sub : V⊆F.nodes) :
    1-2*(∑p∈V,nettleWeight p)≤∏p∈V,(1-2*nettleWeight p) := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert p V hp ih =>
    rw [prod_insert hp,sum_insert hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih ((subset_insert _ _).trans sub))
      (sage_weight (F.large p (sub (mem_insert_self _ _)))))
    have wt (x : ℕ) : 0≤nettleWeight x := by unfold nettleWeight;positivity
    nlinarith only [mul_nonneg (wt p) (sum_nonneg (s:=V) (fun x _ => wt x))]

theorem sage_deficit (lt : F.value<2^F.width) :
    ((2^F.width-F.value:ℕ):ℚ) ≤ 2*(2:ℚ)^F.width*(∑p∈F.leaves,nettleWeight p) := by
  have cmp := (mul_le_mul_of_nonneg_left
    (sage_union F F.leaves (filter_subset _ _)) (by positivity : 0≤(2:ℚ)^F.width)).trans
      (sage_balance F)
  rw [Nat.cast_sub lt.le,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [cmp]

theorem sage_cap (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p) :
    3*(2^F.width-F.value)*2^F.cost m < 8*2^F.width := by
  obtain ⟨eq,_,_⟩ := nettle_leaf F (nettle_least F mm least)
  have low := (nettle_interval F mm least rfl rfl rfl).2.2.1
  have lt : F.value<2^F.width := by have := (show 0<2^(F.width-F.cost m) by positivity);omega
  have all (p : ℕ) (hp : p∈F.leaves) : F.cost m≤F.cost p := by
    obtain ⟨pe,_⟩ := nettle_leaf F hp
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    have := least p (mem_filter.mp hp).1
    omega
  have gr := nettle_geometric F F.leaves (Subset.refl _) all
  have l := mul_le_mul_of_nonneg_right (sage_deficit F lt) (by positivity : 0≤(2:ℚ)^F.cost m)
  have r := mul_lt_mul_of_pos_right gr (by positivity : 0<(2:ℚ)^F.width)
  have cmp : 3*((2^F.width-F.value:ℕ):ℚ)*(2:ℚ)^F.cost m<8*(2:ℚ)^F.width := by
    linarith only [l,r]
  exact_mod_cast cmp

theorem sage_single (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (single : ∀p∈F.leaves,p=m) :
    (2^F.width-F.value)*2^F.cost m ≤ 2*2^F.width := by
  have ml := nettle_least F mm least
  have eq := (nettle_leaf F ml).1
  have low := (nettle_interval F mm least rfl rfl rfl).2.2.1
  have lt : F.value<2^F.width := by have := (show 0<2^(F.width-F.cost m) by positivity);omega
  have leaves : F.leaves={m} := eq_singleton_iff_unique_mem.mpr ⟨ml,single⟩
  have df := sage_deficit F lt
  rw [leaves,sum_singleton,nettleWeight,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at df
  rw [←eq]
  exact_mod_cast df

#print axioms sage_union
#print axioms sage_deficit
#print axioms sage_cap
#print axioms sage_single

end FiveSeedForest
