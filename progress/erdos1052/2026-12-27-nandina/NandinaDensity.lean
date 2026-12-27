import NandinaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

noncomputable def ndnStandard (R : ℕ) := ndnExceptions R (14*R/5) (R/2)
noncomputable def ndnWide (R : ℕ) := ndnExceptions R (88*R/25) (7*R/10)

theorem ndn_standard_card (lo : 4≤R) :
    (ndnStandard R).card≤2^(22+(7*R+8)/9) := by
  unfold ndnStandard
  apply (ndn_count (by omega : 8≤14*R/5) (by omega : R/2+1≤R)).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ndn_wide_card (lo : 4≤R) :
    (ndnWide R).card≤2^(22+(44*R+44)/45) := by
  unfold ndnWide
  apply (ndn_count (by omega : 8≤88*R/25) (by omega : 7*R/10+1≤R)).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ndn_standard_rate (large : 9*(b+23)≤2*R) :
    2^b*(ndnStandard R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (ndn_standard_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ndn_wide_rate (large : 45*(b+23)≤R) :
    2^b*(ndnWide R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (ndn_wide_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ndn_at_256 (large : 256≤R) : 2^33*(ndnStandard R).card≤2^(R-1) :=
  ndn_standard_rate (by omega)

theorem ndn_uniform (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(22+(7*R+8)/9) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        (padicValNat 2 n).Prime →
        padicValNat 2 n-2*bayWidth d≤max (14*R/5) (Nat.log 2 (padicValNat 2 n)+R/2) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨ndnStandard R,ndn_subset _ _ _,ndn_standard_card lo,?_⟩
  intro n S d D free ep le clear
  exact ndn_height (R:=R) (U:=14*R/5) (k:=R/2) D free ep (by omega) (by omega) le clear

theorem ndn_uniform_wide (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(22+(44*R+44)/45) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        (padicValNat 2 n).Prime →
        padicValNat 2 n-2*bayWidth d≤max (88*R/25) (Nat.log 2 (padicValNat 2 n)+7*R/10) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨ndnWide R,ndn_subset _ _ _,ndn_wide_card lo,?_⟩
  intro n S d D free ep le clear
  exact ndn_height (R:=R) (U:=88*R/25) (k:=7*R/10) D free ep (by omega) (by omega) le clear

#print axioms ndn_standard_card
#print axioms ndn_wide_card
#print axioms ndn_standard_rate
#print axioms ndn_wide_rate
#print axioms ndn_at_256
#print axioms ndn_uniform
#print axioms ndn_uniform_wide

end FiveSeedForest
