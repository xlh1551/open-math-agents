import RudbeckiaJoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M P N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

noncomputable def rdkStandard (R : ℕ) :=
  rdkJoint R (23*R/5) R (14*R/5) (R/2) (mhnStandard R) (23*R/10) ((7*R+9)/10)

noncomputable def rdkWide (R : ℕ) :=
  rdkJoint R (141*R/25) (7*R/5) (88*R/25) (7*R/10) (mhnWide R) (141*R/50) ((9*R+9)/10)

theorem rdk_standard_card (lo : 4≤R) :
    (rdkStandard R).card≤2^(31+(7*R+8)/9) := by
  unfold rdkStandard
  apply rdk_joint_card _ (ndn_standard_card lo) (mhn_standard_card (by omega : 1≤R))
  all_goals omega

theorem rdk_wide_card (lo : 4≤R) :
    (rdkWide R).card≤2^(31+(44*R+44)/45) := by
  unfold rdkWide
  apply rdk_joint_card _ (ndn_wide_card lo) (mhn_wide_card (by omega : 1≤R))
  all_goals omega

theorem rdk_standard_rate (large : 9*(b+32)≤2*R) :
    2^b*(rdkStandard R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (rdk_standard_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rdk_wide_rate (large : 45*(b+32)≤R) :
    2^b*(rdkWide R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (rdk_wide_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rdk_uniform (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(7*R+8)/9) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        RdkRange (23*R/5) R (14*R/5) (R/2) (3*R) ((7*R+9)/10) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨rdkStandard R,rdk_subset _ _ _ _ _ _ _ _,rdk_standard_card lo,?_⟩
  intro n S d D free win clear
  refine rdk_height (R:=R) (W:=mhnStandard R) (A:=(23*R/10)) (K:=((7*R+9)/10)) D free
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ win clear
  intro p pp fac le hp
  exact mhn_standard_height D free pp fac (by omega) le hp

theorem rdk_uniform_wide (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(44*R+44)/45) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        RdkRange (141*R/25) (7*R/5) (88*R/25) (7*R/10) (93*R/25) ((9*R+9)/10) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨rdkWide R,rdk_subset _ _ _ _ _ _ _ _,rdk_wide_card lo,?_⟩
  intro n S d D free win clear
  refine rdk_height (R:=R) (W:=mhnWide R) (A:=(141*R/50)) (K:=((9*R+9)/10)) D free
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ win clear
  intro p pp fac le hp
  exact mhn_wide_height (R:=R) D free pp fac (by omega) (by omega) hp

theorem rdk_full_close_256 (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (lt : p<r) (near : r<2*p)
    (le : elmDistance e (2*bayWidth d)≤256) (gap : 2*p-r≤13) : RdkClose 256 e := by
  refine Or.inr ⟨d,bad,le,p,r,pp,rp,lt,near,fac,?_⟩
  have res := (show e%6=1 by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue)
  unfold elmDistance at le ⊢
  omega

theorem rdk_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → r.Prime → p<r → r<2*p → padicValNat 2 n=p*r →
        elmDistance (padicValNat 2 n) (2*bayWidth d)≤256 →
        (2*p-r≤53 ∨ elmDistance (padicValNat 2 n) (2*bayWidth d)+2*(2*p-r)≤361) →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,h⟩ := rdk_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d p r D free pp rp lt near fac le gap clear
  refine h n S d D free (Or.inr ⟨le,p,r,pp,rp,lt,near,fac,?_⟩) clear
  have := D.residue
  unfold elmDistance at le gap ⊢
  omega

#print axioms rdk_standard_card
#print axioms rdk_wide_card
#print axioms rdk_standard_rate
#print axioms rdk_wide_rate
#print axioms rdk_uniform
#print axioms rdk_uniform_wide
#print axioms rdk_full_close_256
#print axioms rdk_at_256

end FiveSeedForest
