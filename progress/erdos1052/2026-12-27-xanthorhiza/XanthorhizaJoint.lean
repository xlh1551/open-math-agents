import XanthorhizaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B G K R T U V X Y f k : ℕ}

attribute [local irreducible] mhnPrior_quillAll tclZeros tclAll uroAll uroShiftAll vlsAll whgAll
  xrhIAll xrhFAll

noncomputable def xrhJoint (R T U V k : ℕ) (W : Finset ℕ) (A K X Y B : ℕ) :=
  whgJoint R T U V k W A K X Y B ∪ (xrhIAll R B ∪ xrhFAll R B)

theorem xrh_joint_subset {W : Finset ℕ} (hb : UroBudget R B f) :
    xrhJoint R T U V k W A K X Y B ⊆ range (2^R) :=
  union_subset (whg_joint_subset hb) (union_subset (xrh_isubset R B) (xrh_fsubset R B))

theorem xrh_joint_card {W : Finset ℕ}
    (h : TClBudget R T U G X Y f) (hb : UroBudget R B f) (tight : UroBudget R B (f-1))
    (cap : (5*((T+U-12)/2)+17)/18+1≤f)
    (prime : (ndnExceptions R V k).card≤2^(22+f)) (sq : W.card≤2^(13+f))
    (width : U≤2*R) (span : A+K≤4*R) (room : K+2*(R/26)≤f) (pos : 1≤A) (kl : K≤R) :
    (xrhJoint R T U V k W A K X Y B).card≤2^(31+f) := by
  have small : (range (64*R)).card≤2^f := by rw [card_range]; exact hb.2.2.1
  have exponent : 28+(f-1)=27+f := by
    have hR := hb.1
    have size := hb.2.2.1
    by_cases zero : f=0
    · rw [zero,pow_zero] at size
      omega
    · omega
  have previous : (vlsJoint R T U V k W A K X Y B).card≤
      (2^30+2^22+2^13+2^20+2^22+2^20+2^26+2^28+1)*2^f+2*2^(28+(f-1)) := by
    have old := (card_union_le _ _).trans (Nat.add_le_add
      (uro_prior_card h cap prime sq width span room pos kl) (uro_all_card tight))
    have prev := (card_union_le _ _).trans (Nat.add_le_add old small)
    unfold vlsJoint uroShiftJoint uroJoint
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add_right (card_union_le _ _) _).trans
    rw [Nat.add_assoc]
    apply (Nat.add_le_add prev (vls_both_card tight)).trans
    exact le_of_eq (by ring)
  have both := whg_both_card tight
  have integer := xrh_iall_card tight
  have fractional := xrh_fall_card tight
  unfold xrhJoint whgJoint
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_left (card_union_le _ _) _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_left (card_union_le _ _) _) _).trans
  rw [exponent,pow_add] at previous both integer fractional
  rw [pow_add]
  norm_num at previous both integer fractional ⊢
  omega

#print axioms xrh_joint_subset
#print axioms xrh_joint_card

end FiveSeedForest
