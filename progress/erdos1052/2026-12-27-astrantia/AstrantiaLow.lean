import AstrantiaCutoff
import AstrantiaTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p q r z d : ℕ} {S T U D : Finset ℕ}

theorem ast_rest (small : astSmall U⊆D) :
    ∀ q∈U \ D,512≤q := by
  intro q m
  obtain ⟨qm,out⟩ := mem_sdiff.mp m
  exact le_of_not_gt (fun lt => out (small (mem_filter.mpr ⟨qm,lt⟩)))

theorem ast_low_tail (free : AstFree U) (eq : D=astSmall U) :
    1-2*(((astHeads D).card:ℚ)/511+8/(21*512))≤arnRatio (U \ D) := by
  have sub : D⊆U := by rw [eq];exact filter_subset _ _
  have floor := ast_rest (show astSmall U⊆D by rw [eq])
  let B := astCross U (U \ D)
  have inc : B⊆U := fun _ m => (mem_sdiff.mp (ast_cross m).1).1
  have keep : ∀ q∈B,∃ s∈astHeads D,s∈U ∧ s∣q+1 := by
    intro q m
    obtain ⟨s,sm,hit⟩ := (ast_cross m).2.2
    exact ⟨s,mem_filter.mpr (ast_head free sub m sm hit),sm,hit⟩
  have cut := ast_loss free inc (by decide : 0<511)
    (fun q m => floor q (ast_cross m).1) keep
  have h := ast_tail free (sdiff_subset : U \ D⊆U) (by decide : 3≤9) ⟨4,rfl⟩
    (fun q m => floor q (mem_filter.mp (mem_filter.mp m).1).1) cut
  norm_num1 at h ⊢
  exact h

theorem ast_nonneg (D : Finset ℕ) : 0≤arnRatio D := by
  unfold arnRatio
  exact prod_nonneg (fun _ _ => by positivity)

theorem ast_upper_piece (rm : r∈T) (sub : D⊆T.erase r) : arnRatio T≤arnRatio D := by
  rw [ast_erase rm,ast_piece sub]
  have bound : (r:ℚ)/(r+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  exact (mul_le_of_le_one_left (mul_nonneg (ast_nonneg _) (ast_nonneg _)) bound).trans
    (mul_le_of_le_one_right (ast_nonneg _) (arn_upper _))

theorem ast_lower_piece {R : ℕ} {x : ℚ} (rm : r∈T) (sub : D⊆T.erase r)
    (lo : R≤r) (loss : x≤arnRatio (T.erase r \ D)) :
    arnRatio D*((R:ℚ)/(R+1))*x≤arnRatio T := by
  rw [ast_erase rm,ast_piece sub,mul_comm (arnRatio D) ((R:ℚ)/(R+1)),mul_assoc]
  have small := mul_le_mul_of_nonneg_left loss (ast_nonneg D)
  exact (mul_le_mul_of_nonneg_left small (by positivity : 0≤(R:ℚ)/(R+1))).trans
    (mul_le_mul_of_nonneg_right (ast_rate lo) (mul_nonneg (ast_nonneg _) (ast_nonneg _)))

theorem ast_low (rm : r∈T) (free : AstFree (T.erase r))
    (floor : astR z≤r) (alt : z=11 ∨ z=17 ∨ z=41 ∨ z=53) (lo : 4≤d) (hi : d≤8)
    (lt : (2:ℚ)^d/(3*z)<arnRatio T)
    (le : arnRatio T≤(1+1/(2:ℚ)^31)*(2:ℚ)^d/(3*z)) :
    astSmall (T.erase r)={7,13,127} ∧ z=53 ∧ d=7 := by
  have sub : astSmall (T.erase r)⊆T.erase r := filter_subset _ _
  exact ast_table (ast_sift free) (ast_small_div free) alt lo hi
    (lt.trans_le (ast_upper_piece rm sub))
    ((ast_lower_piece rm sub floor (ast_low_tail free rfl)).trans le)

#print axioms ast_rest
#print axioms ast_low_tail
#print axioms ast_nonneg
#print axioms ast_upper_piece
#print axioms ast_lower_piece
#print axioms ast_low

end FiveSeedForest
