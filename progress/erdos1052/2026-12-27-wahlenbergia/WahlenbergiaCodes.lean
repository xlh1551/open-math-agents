import WahlenbergiaLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll

noncomputable def whgResult (neg : Bool) (R K D m t o d X Y : ℕ) :=
  (lmnFiber R R (K+3) (uroSwap o X Y) d (uroSwap o Y X)).biUnion
    (fun z => whgLift R D (whgValue neg R D m t z))

def whgX (neg : Bool) (i s t v d : ℕ) :=
  if neg then vlsX i s t v d else uroX i s t v d

def whgY (neg : Bool) (i s t v d : ℕ) :=
  if neg then vlsY i s t v d else uroY i s t v d

noncomputable def whgRow (neg : Bool) (R K : ℕ) (y : ℕ × ℕ × UroCode) :=
  let x := y.2.2
  let D := 2*y.2.1+1
  let t := 2*x.1+1
  let v := x.2.1
  let i := x.2.2.1
  let s := x.2.2.2.1
  let o := x.2.2.2.2.1
  let d := x.2.2.2.2.2+1
  whgResult neg R K D y.1 t o d (whgX neg i s t v d) (whgY neg i s t v d)

noncomputable def whgLayer (neg : Bool) (R B b : ℕ) :=
  (range (2^(b+2)) ×ˢ (range (2^(b+1)) ×ˢ uroCodes R b)).biUnion (whgRow neg R (B-(3*b+4)))

noncomputable def whgAll (neg : Bool) (R B : ℕ) :=
  ((range (B+1)).filter (fun b => 3*b+4≤B)).biUnion (whgLayer neg R B)

theorem whg_result_card (neg : Bool) (room : K+3≤R) (od : Odd D) (hw : Odd d) (m t o X Y : ℕ) :
    (whgResult neg R K D m t o d X Y).card≤2^(K+2)*2 := by
  unfold whgResult
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun z _ => whg_lift_card od R (whgValue neg R D m t z))).trans
  rw [sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  rw [show K+2=R-R+(K+3)-1 by omega]
  exact lmn_fiber_card room le_rfl hw _ _

theorem whg_row_card {y : ℕ × ℕ × UroCode} (neg : Bool) (room : K+3≤R)
    (hy : y∈range (2^(b+2)) ×ˢ (range (2^(b+1)) ×ˢ uroCodes R b)) :
    (whgRow neg R K y).card≤2^(K+2)*2 := by
  have hx := (mem_product.mp (mem_product.mp hy).2).2
  obtain ⟨_,hw⟩ := mem_filter.mp (mem_product.mp (mem_product.mp (mem_product.mp
    (mem_product.mp (mem_product.mp hx).2).2).2).2).2
  exact whg_result_card neg room ⟨y.2.1,rfl⟩ hw _ _ _ _ _

theorem whg_subset (neg : Bool) (R B : ℕ) : whgAll neg R B ⊆ range (2^R) := by
  intro x hx
  obtain ⟨b,_,h⟩ := mem_biUnion.mp hx
  obtain ⟨code,_,hit⟩ := mem_biUnion.mp h
  obtain ⟨z,_,seen⟩ := mem_biUnion.mp hit
  exact (mem_filter.mp seen).1

#print axioms whg_result_card
#print axioms whg_row_card
#print axioms whg_subset

end FiveSeedForest
