import NettleTree
import Mathlib.Tactic.FieldSimp

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable (F : NettleForest)

def nettleWeight (p : ℕ) : ℚ := 1/((p:ℚ)+1)

theorem nettle_balance : 2^F.width*(∏p∈F.nodes,p)=F.value*(∏p∈F.nodes,(p+1)) := by
  have eq := prod_congr (s₁:=F.nodes) rfl (fun p hp => F.expand p hp)
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,←prod_biUnion F.disjoint] at eq
  rw [eq,mul_left_comm F.value]
  unfold NettleForest.value NettleForest.roots NettleForest.width
  rw [prod_sdiff (nettle_inside F)]

theorem nettle_lower (mm : m∈F.nodes) (eq : m+1=2^h) (hc : h≤F.width) :
    2^(F.width-h)≤2^F.width-F.value := by
  let V := F.nodes.erase m
  have pos : 0<∏p∈V,p := prod_pos fun p hp =>
    Nat.zero_lt_of_lt (F.large p (mem_erase.mp hp).2)
  have bal := nettle_balance F
  have prod : (∏p∈V,p)*m=∏p∈F.nodes,p := prod_erase_mul F.nodes _ mm
  have sh : (∏p∈V,(p+1))*(m+1)=∏p∈F.nodes,(p+1) := prod_erase_mul F.nodes (fun p => p+1) mm
  have le : (∏p∈V,p)≤∏p∈V,(p+1) := prod_le_prod' (fun p _ => Nat.le_succ _)
  rw [←prod,←sh] at bal
  have cmp : F.value*(m+1)≤2^F.width*m := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_right_comm,mul_right_comm (2^F.width),mul_assoc F.value,mul_assoc (2^F.width),bal]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)
  have pw : 2^(F.width-h)*2^h=2^F.width := by rw [←pow_add,Nat.sub_add_cancel hc]
  apply Nat.le_sub_of_add_le
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^h by positivity)
  rw [add_mul,pw,←eq]
  linarith only [cmp]

theorem nettle_union (V : Finset ℕ) :
    (∏p∈V,((p:ℚ)+1)) ≤ (∏p∈V,(p:ℚ))+(∏p∈V,((p:ℚ)+1))*(∑p∈V,nettleWeight p) := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert p U hp ih =>
    rw [prod_insert hp,prod_insert hp,sum_insert hp]
    have e : ((p:ℚ)+1)*nettleWeight p=1 := by unfold nettleWeight;field_simp
    have sw : 0≤∑p∈U,nettleWeight p := sum_nonneg fun i _ => by unfold nettleWeight;positivity
    have pp : 0≤∏p∈U,((p:ℚ)+1) := prod_nonneg fun _ _ => by positivity
    nlinarith only [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α:=ℚ) p),
      congrArg (fun x => x*(∏p∈U,((p:ℚ)+1))) e,mul_nonneg pp sw]

theorem nettle_deficit (lt : F.value<2^F.width) :
    ((2^F.width-F.value:ℕ):ℚ)≤(2:ℚ)^F.width*(∑p∈F.nodes,nettleWeight p) := by
  have bal : (2:ℚ)^F.width*(∏p∈F.nodes,(p:ℚ))=F.value*(∏p∈F.nodes,((p:ℚ)+1)) := by
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_two,Nat.cast_pow] using
      congrArg (fun x : ℕ => (x:ℚ)) (nettle_balance F)
  have pos : 0<∏p∈F.nodes,((p:ℚ)+1) := prod_pos fun _ _ => by positivity
  apply le_of_mul_le_mul_right _ pos
  rw [Nat.cast_sub lt.le,Nat.cast_pow,Nat.cast_two]
  nlinarith only [bal,mul_le_mul_of_nonneg_left (nettle_union F.nodes)
    (show 0≤(2:ℚ)^F.width by positivity)]

#print axioms nettle_balance
#print axioms nettle_lower
#print axioms nettle_union
#print axioms nettle_deficit

end FiveSeedForest
