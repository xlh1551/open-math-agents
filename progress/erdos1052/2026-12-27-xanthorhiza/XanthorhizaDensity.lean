import XanthorhizaHeight
import XanthorhizaBudget

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll tclZeros tclAll uroAll uroShiftAll vlsAll whgAll xrhIAll xrhFAll

theorem xrh_uniform (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(7*R+8)/9) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        padicValNat 2 n%2^R∉E →
        XrhConclusion (23*R/5) R (14*R/5) (R/2) (3*R) ((7*R+9)/10) (2*R/5) (padicValNat 2 n) (bayWidth d) (bayHeight d) := by
  by_cases full : R≤31+(7*R+8)/9
  · refine ⟨range (2^R),Finset.Subset.refl _,?_,?_⟩
    · rw [card_range]
      exact Nat.pow_le_pow_right (by decide) full
    intro n S d D free clear
    exact False.elim (clear (mem_range.mpr (Nat.mod_lt _ (by positivity))))
  obtain ⟨X,Y,h⟩ := tcl_standard R (lt_of_not_ge full)
  have hb := uro_standard R (lt_of_not_ge full)
  have tight := xrh_standard R (lt_of_not_ge full)
  refine ⟨xrhJoint R (23*R/5) R (14*R/5) (R/2) (mhnStandard R) (23*R/10) ((7*R+9)/10) X Y (2*R/5),xrh_joint_subset hb,?_,?_⟩
  · apply xrh_joint_card h hb tight _ (ndn_standard_card lo) (mhn_standard_card (by omega : 1≤R))
    all_goals omega
  intro n S d D free clear
  refine xrh_height (R:=R) (W:=mhnStandard R) (A:=(23*R/10)) (K:=((7*R+9)/10)) D free h hb (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ clear
  intro p pp fac le hp
  exact mhn_standard_height D free pp fac (by omega) le hp

theorem xrh_uniform_wide (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(44*R+44)/45) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        padicValNat 2 n%2^R∉E →
        XrhConclusion (141*R/25) (7*R/5) (88*R/25) (7*R/10) (93*R/25) ((9*R+9)/10) (3*R/5) (padicValNat 2 n) (bayWidth d) (bayHeight d) := by
  by_cases full : R≤31+(44*R+44)/45
  · refine ⟨range (2^R),Finset.Subset.refl _,?_,?_⟩
    · rw [card_range]
      exact Nat.pow_le_pow_right (by decide) full
    intro n S d D free clear
    exact False.elim (clear (mem_range.mpr (Nat.mod_lt _ (by positivity))))
  obtain ⟨X,Y,h⟩ := tcl_wide R (lt_of_not_ge full)
  have hb := uro_wide R (lt_of_not_ge full)
  have tight := xrh_wide R (lt_of_not_ge full)
  refine ⟨xrhJoint R (141*R/25) (7*R/5) (88*R/25) (7*R/10) (mhnWide R) (141*R/50) ((9*R+9)/10) X Y (3*R/5),xrh_joint_subset hb,?_,?_⟩
  · apply xrh_joint_card h hb tight _ (ndn_wide_card lo) (mhn_wide_card (by omega : 1≤R))
    all_goals omega
  intro n S d D free clear
  refine xrh_height (R:=R) (W:=mhnWide R) (A:=(141*R/50)) (K:=((9*R+9)/10)) D free h hb (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ clear
  intro p pp fac le hp
  exact mhn_wide_height (R:=R) D free pp fac (by omega) (by omega) hp

#print axioms xrh_uniform
#print axioms xrh_uniform_wide

end FiveSeedForest
