import UrospermumShiftWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll tclZeros tclAll uroAll uroShiftAll

noncomputable def uroShiftJoint (R T U V k : ℕ) (W : Finset ℕ) (A K X Y B : ℕ) :=
  uroJoint R T U V k W A K X Y B ∪ uroShiftAll R B

theorem uro_shift_joint_subset {W : Finset ℕ} (hb : UroBudget R B f) :
    uroShiftJoint R T U V k W A K X Y B ⊆ range (2^R) :=
  union_subset (uro_joint_subset hb) (uro_shift_subset R B)

theorem uro_shift_joint_card {W : Finset ℕ}
    (h : TClBudget R T U G X Y f) (hb : UroBudget R B f)
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f))
    (width : U≤2*R) (span : A+K≤4*R) (room : K+2*(R/26)≤f) (pos : 1≤A) (kl : K≤R) :
    (uroShiftJoint R T U V k W A K X Y B).card≤2^(31+f) := by
  have small : (range (64*R)).card≤2^f := by rw [card_range];exact hb.2.2.1
  have old := (card_union_le _ _).trans (Nat.add_le_add
    (uro_prior_card h cap prime sq width span room pos kl) (uro_all_card hb))
  have prev := (card_union_le _ _).trans (Nat.add_le_add old small)
  unfold uroShiftJoint uroJoint
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add prev (uro_shift_card hb)).trans
  rw [pow_add,pow_add,←add_mul,←Nat.succ_mul,←add_mul]
  exact Nat.mul_le_mul_right _ (by decide)

def UroShiftRange (T U V k G K B e j : ℕ) : Prop :=
  UroRange T U V k G K B e j ∨ UroShiftFamily B e j

#print axioms uro_shift_joint_subset
#print axioms uro_shift_joint_card

end FiveSeedForest
