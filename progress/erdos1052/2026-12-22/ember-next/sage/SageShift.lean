import RoseSharp
import NettleHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable (F : NettleForest)

theorem sage_weight (hp : 1<p) : 0≤1-2*nettleWeight p := by
  unfold nettleWeight
  rw [sub_nonneg,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have hp' : (1:ℚ)<p := by exact_mod_cast hp
  linarith

theorem sage_local (hp : p∈F.nodes) :
    (2:ℚ)^F.cost p * (if F.kids p=∅ then 1-2*nettleWeight p else 1) *
      (∏x∈F.kids p,((x-1:ℕ):ℚ)) ≤ ((p-1:ℕ):ℚ) := by
  have exp := F.expand p hp
  have big := F.large p hp
  split_ifs with nil
  · rw [nil,prod_empty,mul_one] at exp
    rw [nil,prod_empty,mul_one,Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
    have eq : (2:ℚ)^F.cost p=p+1 := by exact_mod_cast exp.symm
    rw [eq,nettleWeight]
    field_simp
    linarith
  rw [mul_one]
  have cmp : (∏x∈F.kids p,(x-1))<∏x∈F.kids p,x := by
    apply prod_lt_prod_of_nonempty _ _ (nonempty_iff_ne_empty.mpr nil)
    · intro x hx
      have := F.large x (F.inside p hp hx)
      omega
    intro x hx
    have := F.large x (F.inside p hp hx)
    omega
  have v : 2≤2^F.cost p := Nat.pow_le_pow_right (by decide : 0<2) (F.positive p hp)
  have aux := Nat.mul_le_mul_left (2^F.cost p) (show (∏x∈F.kids p,(x-1))+1≤_ from cmp)
  rw [mul_add,mul_one] at aux
  exact_mod_cast (show 2^F.cost p*(∏x∈F.kids p,(x-1))≤p-1 by omega)

theorem sage_balance :
    (2:ℚ)^F.width * (∏p∈F.leaves,(1-2*nettleWeight p))≤F.value := by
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
    unfold NettleForest.value NettleForest.roots
    rw [Nat.cast_prod]
    exact prod_le_prod (fun _ _ => by positivity) (fun x _ => by exact_mod_cast Nat.sub_le x 1)
  apply mul_nonneg _ (prod_nonneg (fun i _ => by positivity))
  apply mul_nonneg (by positivity)
  split
  · exact sage_weight (F.large p hp)
  exact zero_le_one

#print axioms sage_weight
#print axioms sage_local
#print axioms sage_balance

end FiveSeedForest
