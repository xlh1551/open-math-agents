import NandinaFactors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll

noncomputable def ndnLevel (U i : ℕ) : Finset ℕ :=
  ((mhnPrior_quillAll (1+2*i)).filter fun A => Odd (A+1)).biUnion fun A =>
    (ndnQuot (1+2*i) A).biUnion fun q =>
      ndnFactors U (3+2^(9+2*i)-(2^((9+2*i+3)/2)+q)) ∪
      ndnFactors U (3+2^(9+2*i)+2^((9+2*i+3)/2)-q)

noncomputable def ndnLarge (R k : ℕ) : Finset ℕ :=
  ((mhnPrior_quillAll R).filter fun A => Odd (A+1)).biUnion fun A =>
    lmnFiber R R (k+1) 1 (A+1) (3*(A+1))

theorem ndn_row_card (a U u : ℕ) (odd : Odd (A+1)) :
    ((ndnQuot a A).biUnion fun q =>
      ndnFactors U (3+2^u-(2^((u+3)/2)+q)) ∪
      ndnFactors U (3+2^u+2^((u+3)/2)-q)).card≤6 := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=ndnQuot a A) (g:=fun _ => 6) ?_).trans
  · rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right 6 (ndn_quot_card a odd)).trans (by decide)
  intro q _
  exact (card_union_le _ _).trans (Nat.add_le_add (ndn_factors_card _ _) (ndn_factors_card _ _))

theorem ndn_level_card (U i : ℕ) :
    33^(1+2*i)*(ndnLevel U i).card ≤ 6*776057*40^(1+2*i) := by
  have step : (ndnLevel U i).card≤(mhnPrior_quillAll (1+2*i)).card*6 := by
    unfold ndnLevel
    apply card_biUnion_le.trans
    apply (sum_le_sum (s:=(mhnPrior_quillAll (1+2*i)).filter fun A => Odd (A+1))
      (fun A ha => ndn_row_card (1+2*i) U (9+2*i) (mem_filter.mp ha).2)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  apply (Nat.mul_le_mul_left _ step).trans
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ (mhnPrior_quill_all_count _)).trans (le_of_eq (by ring))

theorem ndn_large_card (le : k+1≤R) :
    (ndnLarge R k).card≤776057*2^((5*R+17)/18+k) := by
  unfold ndnLarge
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=(mhnPrior_quillAll R).filter fun A => Odd (A+1))
    (fun A ha => lmn_fiber_card le (le_refl R) (mem_filter.mp ha).2 1 (3*(A+1)))).trans
  rw [sum_const,smul_eq_mul,show R-R+(k+1)-1=k by omega,pow_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (mhn_words R))

#print axioms ndn_row_card
#print axioms ndn_level_card
#print axioms ndn_large_card

end FiveSeedForest
