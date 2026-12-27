import QuesneliaJoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M P N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

noncomputable def qsnStandard (R : ℕ) :=
  qsnJoint R (23*R/5) R (14*R/5) (R/2) (mhnStandard R) (23*R/10) ((7*R+9)/10)

noncomputable def qsnWide (R : ℕ) :=
  qsnJoint R (141*R/25) (7*R/5) (88*R/25) (7*R/10) (mhnWide R) (141*R/50) ((9*R+9)/10)

theorem qsn_standard_card (lo : 4≤R) :
    (qsnStandard R).card≤2^(31+(7*R+8)/9) := by
  unfold qsnStandard
  apply qsn_joint_card _ (ndn_standard_card lo) (mhn_standard_card (by omega : 1≤R))
  all_goals omega

theorem qsn_wide_card (lo : 4≤R) :
    (qsnWide R).card≤2^(31+(44*R+44)/45) := by
  unfold qsnWide
  apply qsn_joint_card _ (ndn_wide_card lo) (mhn_wide_card (by omega : 1≤R))
  all_goals omega

theorem qsn_standard_rate (large : 9*(b+32)≤2*R) :
    2^b*(qsnStandard R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (qsn_standard_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem qsn_wide_rate (large : 45*(b+32)≤R) :
    2^b*(qsnWide R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (qsn_wide_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem qsn_uniform (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(7*R+8)/9) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        QsnRange (23*R/5) R (14*R/5) (R/2) (3*R) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨qsnStandard R,qsn_subset _ _ _ _ _ _ _ _,qsn_standard_card lo,?_⟩
  intro n S d D free win clear
  refine qsn_height (R:=R) (W:=mhnStandard R) (A:=(23*R/10)) (K:=((7*R+9)/10)) D free
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ win clear
  intro p pp fac le hp
  exact mhn_standard_height D free pp fac (by omega) le hp

theorem qsn_uniform_wide (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(44*R+44)/45) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        QsnRange (141*R/25) (7*R/5) (88*R/25) (7*R/10) (93*R/25) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨qsnWide R,qsn_subset _ _ _ _ _ _ _ _,qsn_wide_card lo,?_⟩
  intro n S d D free win clear
  refine qsn_height (R:=R) (W:=mhnWide R) (A:=(141*R/50)) (K:=((9*R+9)/10)) D free
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ win clear
  intro p pp fac le hp
  exact mhn_wide_height (R:=R) D free pp fac (by omega) (by omega) hp

theorem qsn_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → r.Prime → 2*p<r → padicValNat 2 n=p*r →
        elmDistance (padicValNat 2 n) (2*bayWidth d)≤256 →
        (r-2*p≤512 ∨ (2*bayWidth d≤padicValNat 2 n ∧ r-2*p≤768)) →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,h⟩ := qsn_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d p r D free pp rp near fac le gap clear
  exact h n S d D free (Or.inr ⟨le,p,r,pp,rp,near,fac,by omega⟩) clear

#print axioms qsn_standard_card
#print axioms qsn_wide_card
#print axioms qsn_standard_rate
#print axioms qsn_wide_rate
#print axioms qsn_uniform
#print axioms qsn_uniform_wide
#print axioms qsn_at_256

end FiveSeedForest
