import NettleWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable (F : NettleForest)

theorem nettle_interval (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (ht : F.cost m=h) (wd : F.width=c) (val : F.value=d) :
    3≤h ∧ h≤c ∧ 2^(c-h)≤2^c-d ∧ 2^c-d<2^(c-h+2) ∧ 2^c<2*d := by
  subst h c d
  obtain ⟨eq,big,_⟩ := nettle_leaf F (nettle_least F mm least)
  have hc : F.cost m≤F.width := single_le_sum (f:=F.cost) (fun _ _ => Nat.zero_le _) mm
  have low := nettle_lower F mm eq hc
  have lt : F.value<2^F.width := by have := (show 0<2^(F.width-F.cost m) by positivity);omega
  have all (p : ℕ) (hp : p∈F.leaves) : F.cost m≤F.cost p := by
    obtain ⟨pe,_⟩ := nettle_leaf F hp
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    have := least p (mem_filter.mp hp).1
    omega
  have geo := nettle_geometric F F.leaves (Subset.refl _) all
  have cap : (2:ℚ)^F.cost m*(∑p∈F.nodes,nettleWeight p)<4 := by
    linarith only [geo,mul_le_mul_of_nonneg_left (nettle_charge F mm least)
      (by positivity : 0≤(2:ℚ)^F.cost m)]
  have up : 2^F.cost m*(2^F.width-F.value)<4*2^F.width := by
    have l := mul_le_mul_of_nonneg_left (nettle_deficit F lt)
      (by positivity : 0≤(2:ℚ)^F.cost m)
    have r := mul_lt_mul_of_pos_right cap (by positivity : 0<(2:ℚ)^F.width)
    have cmp : (2:ℚ)^F.cost m*((2^F.width-F.value:ℕ):ℚ)<4*2^F.width := by
      linarith only [l,r]
    exact_mod_cast cmp
  have high : 2^F.width-F.value<2^(F.width-F.cost m+2) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^F.cost m))
    rw [←pow_add,show F.cost m+(F.width-F.cost m+2)=2+F.width by omega,pow_add]
    exact up
  have sz : 8≤2^F.cost m := Nat.pow_le_pow_right (by decide : 0<2) big
  have := Nat.mul_le_mul_right (2^F.width-F.value) sz
  exact ⟨big,hc,low,high,by omega⟩

theorem nettle_value_three : F.value%3=1 := by
  have good (V : Finset ℕ) (sub : V⊆F.nodes) : (∏p∈V,p)%3=1 := by
    induction V using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      rw [prod_insert hx,Nat.mul_mod,F.residue x (sub (mem_insert_self _ _)),
        ih ((subset_insert _ _).trans sub)]
  exact good _ sdiff_subset

theorem nettle_value_large (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p) :
    1<F.value := by
  obtain ⟨big,hc,_,_,near⟩ := nettle_interval F mm least rfl rfl rfl
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤F.width by omega)
  omega

#print axioms nettle_interval
#print axioms nettle_value_three
#print axioms nettle_value_large

end FiveSeedForest
