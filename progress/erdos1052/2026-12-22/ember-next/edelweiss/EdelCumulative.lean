import EdelPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem edel_prefix_card (T : ℕ → ℕ) (X : ℕ) (hp : 1≤X)
    (acc : ∀l,(edelAccum T l).card^a≤2^c*(2^l)^b)
    (small : 100^a≤2^d) (large : 2^c≤2^d*50^b) :
    (edelPrefix T X).card^a≤2^d*X^b := by
  let l := Nat.log 2 (X/100)+1
  by_cases low : X<100
  · have sub : edelPrefix T X⊆range 100 := fun e he =>
      mem_range.mpr ((mem_filter.mp he).2.trans_lt low)
    have bound := (card_le_card sub).trans_eq (card_range _)
    exact ((Nat.pow_le_pow_left bound a).trans small).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have lg := Nat.pow_log_le_self 2 (show X/100≠0 by omega)
  have size : 50*2^l≤X := by unfold l;rw [pow_succ];omega
  have sub : (edelPrefix T X).card≤(edelAccum T l).card := card_filter_le _ _
  apply ((Nat.pow_le_pow_left sub a).trans (acc l)).trans
  apply (Nat.mul_le_mul_right _ large).trans
  rw [mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size b)

theorem edel_log_size (hk : 5≤k) : 32≤(2:ℕ)^k :=
  Nat.pow_le_pow_right (by decide : 0<2) hk

theorem edel_prefix_five (hp : 1≤X) :
    (edelPrefix (fun k => 3*k) X).card^10≤2^183*X^9 := by
  refine edel_prefix_card (c:=233) _ _ hp ?_ (by decide) (by decide)
  refine edel_accum_card (d:=230) _ ?_ (by decide) (by decide) (by decide)
  intro k hk
  have bd := edel_card_five (edel_log_size hk)
  rwa [Nat.log_pow (by decide : 1<2)] at bd

theorem edel_prefix_wide (hp : 1≤X) :
    (edelPrefix (fun k => 13*k/4) X).card^40≤2^708*X^39 := by
  refine edel_prefix_card (c:=928) _ _ hp ?_ (by decide) (by decide)
  refine edel_accum_card (d:=920) _ ?_ (by decide) (by decide) (by decide)
  intro k hk
  have bd := edel_card_wide (edel_log_size hk)
  rwa [Nat.log_pow (by decide : 1<2)] at bd

#print axioms edel_prefix_card
#print axioms edel_log_size
#print axioms edel_prefix_five
#print axioms edel_prefix_wide

end FiveSeedForest
