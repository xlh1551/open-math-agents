import TracheliumSlack

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def tclValue (N m u v c i x y l : ℕ) :=
  let g := tclGap N m u v c
  tthDelta m g (tclSide u c) (2^((u+1)/2)) (2^((m+g-1)/2))
    (if i=0 then l else 0) (if i=0 then 0 else l) x y

abbrev TclCode := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def tclCodes (N U K v : ℕ) :=
  range ((U+1)/2) ×ˢ (range 2 ×ˢ (range 2 ×ˢ (range 2 ×ˢ (range 2 ×ˢ range (tclLen N U K v)))))

noncomputable def tclRow (A N m v : ℕ) (z : TclCode) :=
  (sldFactors m A (tclValue N m (2*z.1+1) v z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)).image
    (fun r => ((r-tclGap N m (2*z.1+1) v z.2.1)/m)*r)

noncomputable def tclBand (A K U m v : ℕ) :=
  (tclCodes (A+K) U K v).biUnion (tclRow A (A+K) m v)

noncomputable def tclTail (A K U m : ℕ) :=
  (range (A+K+1)).biUnion (tclBand A K U m)

noncomputable def tclAll (A K U : ℕ) :=
  (range (A+K+1)).biUnion (tclTail A K U)

def tclSum (N U K : ℕ) := (N+1)*tclY N U + 2^(K+1) + (N+1)

theorem tcl_row_card (A N m v : ℕ) (z : TclCode) : (tclRow A N m v z).card≤5*m :=
  card_image_le.trans (sld_factors_card _ _ _)

theorem tcl_band_card (A K U m v : ℕ) :
    (tclBand A K U m v).card≤40*m*(U+1)*tclLen (A+K) U K v := by
  unfold tclBand
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=tclCodes (A+K) U K v) (fun z _ => tcl_row_card A (A+K) m v z)).trans
  rw [sum_const,smul_eq_mul]
  unfold tclCodes
  simp only [card_product,card_range]
  calc
    _ = 40*m*(2*((U+1)/2))*tclLen (A+K) U K v := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem tcl_tail_card (A K U m : ℕ) :
    (tclTail A K U m).card≤40*m*(U+1)*tclSum (A+K) U K := by
  unfold tclTail
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range (A+K+1)) (fun v _ => tcl_band_card A K U m v)).trans
  rw [←mul_sum]
  apply Nat.mul_le_mul_left
  simp only [tclLen,sum_add_distrib,sum_const,card_range,smul_eq_mul,tclSum]
  have := tth_geo (A+K+1) K
  omega

theorem tcl_all_card (A K U : ℕ) :
    (tclAll A K U).card≤40*(A+K+1)^2*(U+1)*tclSum (A+K) U K := by
  have bd : ∀ m ∈ range (A+K+1), (tclTail A K U m).card≤40*(A+K+1)*(U+1)*tclSum (A+K) U K := by
    intro m hm
    exact (tcl_tail_card A K U m).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (mem_range.mp hm).le)))
  unfold tclAll
  apply card_biUnion_le.trans
  apply (sum_le_sum bd).trans
  rw [sum_const,smul_eq_mul,card_range]
  exact le_of_eq (by ring)

#print axioms tcl_row_card
#print axioms tcl_band_card
#print axioms tcl_tail_card
#print axioms tcl_all_card

end FiveSeedForest
