import UrospermumCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll tclZeros tclAll uroAll

noncomputable def uroJoint (R T U V k : ℕ) (W : Finset ℕ) (A K X Y B : ℕ) :=
  (tclJoint R T U V k W A K X Y ∪ uroAll R B) ∪ range (64*R)

theorem uro_joint_subset {W : Finset ℕ} (hb : UroBudget R B f) :
    uroJoint R T U V k W A K X Y B ⊆ range (2^R) :=
  union_subset (union_subset (tcl_subset _ _ _ _ _ _ _ _ _ _) (uro_subset R B))
    (range_mono hb.2.2.2.1)

theorem uro_prior_card {W : Finset ℕ}
    (h : TClBudget R T U G X Y f)
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f))
    (width : U≤2*R) (span : A+K≤4*R) (room : K+2*(R/26)≤f) (pos : 1≤A) (kl : K≤R) :
    (tclJoint R T U V k W A K X Y).card≤(2^30+(2^22+2^13)+2^20+2^22+2^20+2^26+2^28)*2^f := by
  have zeros := (tcl_zeros_card R U (X+Y)).trans (tcl_zero_budget h)
  have extra := (tcl_all_card X Y U).trans (tcl_pos_budget h)
  unfold tclJoint rdkJoint
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (rdk_prior_card cap prime sq width span room pos)
      (card_image_le.trans (rdk_tail_budget A width kl room)))) zeros)) (card_image_le.trans extra)).trans
  rw [pow_add,pow_add,pow_add,←add_mul,←add_mul,←add_mul]

theorem uro_joint_card {W : Finset ℕ}
    (h : TClBudget R T U G X Y f) (hb : UroBudget R B f)
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f))
    (width : U≤2*R) (span : A+K≤4*R) (room : K+2*(R/26)≤f) (pos : 1≤A) (kl : K≤R) :
    (uroJoint R T U V k W A K X Y B).card≤2^(31+f) := by
  have small : (range (64*R)).card≤2^f := by rw [card_range];exact hb.2.2.1
  unfold uroJoint
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    (uro_prior_card h cap prime sq width span room pos kl) (uro_all_card hb))) small).trans
  rw [pow_add,pow_add,←add_mul,←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by decide)

def UroRange (T U V k G K B e j : ℕ) : Prop :=
  TclRange T U V k G K e j ∨ UroFamily B e j

#print axioms uro_joint_subset
#print axioms uro_prior_card
#print axioms uro_joint_card

end FiveSeedForest
