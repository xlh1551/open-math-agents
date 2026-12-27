import TagetesJoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

noncomputable def tgtStandard (R : ℕ) :=
  tgtJoint R (23*R/5) R (14*R/5) (R/2) (mhnStandard R) (23*R/10) ((7*R+9)/10)

noncomputable def tgtWide (R : ℕ) :=
  tgtJoint R (141*R/25) (7*R/5) (88*R/25) (7*R/10) (mhnWide R) (141*R/50) ((9*R+9)/10)

theorem tgt_standard_card (lo : 4≤R) :
    (tgtStandard R).card≤2^(31+(7*R+8)/9) := by
  unfold tgtStandard
  apply tgt_joint_card _ (ndn_standard_card lo) (mhn_standard_card (by omega : 1≤R))
  all_goals omega

theorem tgt_wide_card (lo : 4≤R) :
    (tgtWide R).card≤2^(31+(44*R+44)/45) := by
  unfold tgtWide
  apply tgt_joint_card _ (ndn_wide_card lo) (mhn_wide_card (by omega : 1≤R))
  all_goals omega

theorem tgt_standard_rate (large : 9*(b+32)≤2*R) :
    2^b*(tgtStandard R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (tgt_standard_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tgt_wide_rate (large : 45*(b+32)≤R) :
    2^b*(tgtWide R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (tgt_wide_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tgt_uniform (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(7*R+8)/9) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        TgtRange (23*R/5) R (14*R/5) (R/2) (3*R) ((7*R+9)/10) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨tgtStandard R,tgt_subset _ _ _ _ _ _ _ _,tgt_standard_card lo,?_⟩
  intro n S d D free win clear
  refine tgt_height (R:=R) (W:=mhnStandard R) (A:=(23*R/10)) (K:=((7*R+9)/10)) D free
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ win clear
  intro p pp fac le hp
  exact mhn_standard_height D free pp fac (by omega) le hp

theorem tgt_uniform_wide (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(44*R+44)/45) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        TgtRange (141*R/25) (7*R/5) (88*R/25) (7*R/10) (93*R/25) ((9*R+9)/10) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨tgtWide R,tgt_subset _ _ _ _ _ _ _ _,tgt_wide_card lo,?_⟩
  intro n S d D free win clear
  refine tgt_height (R:=R) (W:=mhnWide R) (A:=(141*R/50)) (K:=((9*R+9)/10)) D free
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ win clear
  intro p pp fac le hp
  exact mhn_wide_height (R:=R) D free pp fac (by omega) (by omega) hp

#print axioms tgt_standard_card
#print axioms tgt_wide_card
#print axioms tgt_standard_rate
#print axioms tgt_wide_rate
#print axioms tgt_uniform
#print axioms tgt_uniform_wide

end FiveSeedForest
