import OncidiumJoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

noncomputable def oncStandard (R : ℕ) :=
  oncJoint R (23*R/5) R (14*R/5) (R/2) (mhnStandard R)

noncomputable def oncWide (R : ℕ) :=
  oncJoint R (141*R/25) (7*R/5) (88*R/25) (7*R/10) (mhnWide R)

theorem onc_standard_card (lo : 4≤R) :
    (oncStandard R).card≤2^(31+(7*R+8)/9) := by
  unfold oncStandard
  apply onc_joint_card _ (ndn_standard_card lo) (mhn_standard_card (by omega : 1≤R))
  omega

theorem onc_wide_card (lo : 4≤R) :
    (oncWide R).card≤2^(31+(44*R+44)/45) := by
  unfold oncWide
  apply onc_joint_card _ (ndn_wide_card lo) (mhn_wide_card (by omega : 1≤R))
  omega

theorem onc_standard_rate (large : 9*(b+32)≤2*R) :
    2^b*(oncStandard R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (onc_standard_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem onc_wide_rate (large : 45*(b+32)≤R) :
    2^b*(oncWide R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (onc_wide_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem onc_uniform (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(7*R+8)/9) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        OncRange (23*R/5) R (14*R/5) (R/2) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨oncStandard R,onc_subset _ _ _ _ _ _,onc_standard_card lo,?_⟩
  intro n S d D free win clear
  refine onc_height (R:=R) (W:=mhnStandard R) D free (by omega) (by omega) (by omega)
    ?_ win clear
  intro p pp fac le hp
  exact mhn_standard_height D free pp fac (by omega) le hp

theorem onc_uniform_wide (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(44*R+44)/45) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        OncRange (141*R/25) (7*R/5) (88*R/25) (7*R/10) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨oncWide R,onc_subset _ _ _ _ _ _,onc_wide_card lo,?_⟩
  intro n S d D free win clear
  refine onc_height (R:=R) (W:=mhnWide R) D free (by omega) (by omega) (by omega)
    ?_ win clear
  intro p pp fac le hp
  exact mhn_wide_height (R:=R) D free pp fac (by omega) (by omega) hp

theorem onc_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        padicValNat 2 n<2^1178 → elmDistance (padicValNat 2 n) (2*bayWidth d)≤256 →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,h⟩ := onc_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d D free small le clear
  have nz : padicValNat 2 n≠0 := by have := D.residue;omega
  have lt := Nat.log_lt_of_lt_pow nz small
  exact h n S d D free (Or.inl ⟨show Nat.log 2 (padicValNat 2 n)≤1177 by omega,le⟩) clear

#print axioms onc_standard_card
#print axioms onc_wide_card
#print axioms onc_standard_rate
#print axioms onc_wide_rate
#print axioms onc_uniform
#print axioms onc_uniform_wide
#print axioms onc_at_256

end FiveSeedForest
