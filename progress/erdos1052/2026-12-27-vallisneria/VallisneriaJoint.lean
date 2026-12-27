import VallisneriaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B G K R T U V X Y f k : ℕ}

attribute [local irreducible] mhnPrior_quillAll tclZeros tclAll uroAll uroShiftAll vlsAll

noncomputable def vlsJoint (R T U V k : ℕ) (W : Finset ℕ) (A K X Y B : ℕ) :=
  uroShiftJoint R T U V k W A K X Y B ∪ vlsAll R B

theorem vls_joint_subset {W : Finset ℕ} (hb : UroBudget R B f) :
    vlsJoint R T U V k W A K X Y B ⊆ range (2^R) :=
  union_subset (uro_shift_joint_subset hb) (vls_subset R B)

theorem vls_joint_card {W : Finset ℕ}
    (h : TClBudget R T U G X Y f) (hb : UroBudget R B f)
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f))
    (width : U≤2*R) (span : A+K≤4*R) (room : K+2*(R/26)≤f) (pos : 1≤A) (kl : K≤R) :
    (vlsJoint R T U V k W A K X Y B).card≤2^(31+f) := by
  have small : (range (64*R)).card≤2^f := by rw [card_range]; exact hb.2.2.1
  have old := (card_union_le _ _).trans (Nat.add_le_add
    (uro_prior_card h cap prime sq width span room pos kl) (uro_all_card hb))
  have prev := (card_union_le _ _).trans (Nat.add_le_add old small)
  unfold vlsJoint uroShiftJoint uroJoint
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  rw [Nat.add_assoc]
  apply (Nat.add_le_add prev (vls_both_card hb)).trans
  rw [pow_add,pow_add,←add_mul,←Nat.succ_mul,←add_mul]
  exact Nat.mul_le_mul_right _ (by decide)

#print axioms vls_joint_subset
#print axioms vls_joint_card

end FiveSeedForest
