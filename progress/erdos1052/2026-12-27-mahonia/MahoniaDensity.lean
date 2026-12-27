import MahoniaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem mhn_standard_subset (R : ℕ) : mhnStandard R ⊆ range (2^R) :=
  inter_subset_left.trans (mhn_subset _ _)

theorem mhn_standard_fixed (R : ℕ) : 4000*(mhnStandard R).card≤59*2^R :=
  (Nat.mul_le_mul_left 4000 (card_le_card inter_subset_right)).trans (lmn_exceptions_card R)

theorem mhn_standard_card (pos : 1≤R) :
    (mhnStandard R).card≤2^(13+(7*R+8)/9) := by
  by_cases low : R<21
  · apply (card_le_card (mhn_standard_subset R)).trans
    rw [card_range]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (card_le_card inter_subset_left).trans
  apply (mhn_count (by omega : (R-21)/2+1≤R)).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mhn_wide_card (pos : 1≤R) :
    (mhnWide R).card≤2^(13+(44*R+44)/45) := by
  by_cases low : R<21
  · apply (card_le_card (mhn_subset R ((7*R/5-21)/2))).trans
    rw [card_range]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (mhn_count (by omega : (7*R/5-21)/2+1≤R)).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mhn_standard_rate (large : 9*(b+14)≤2*R) :
    2^b*(mhnStandard R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (mhn_standard_card (by omega : 1≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mhn_wide_rate (large : 45*(b+14)≤R) :
    2^b*(mhnWide R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (mhn_wide_card (by omega : 1≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mhn_at_128 (large : 128≤R) : 2^14*(mhnStandard R).card≤2^(R-1) :=
  mhn_standard_rate (by omega)

theorem mhn_at_256 (large : 256≤R) : 2^42*(mhnStandard R).card≤2^(R-1) :=
  mhn_standard_rate (by omega)

theorem mhn_uniform (R : ℕ) (pos : 1≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(13+(7*R+8)/9) ∧
      4000*E.card≤59*2^R ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p^2 → elmDistance (padicValNat 2 n) (2*bayWidth d)≤R →
        p%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨mhnStandard R,mhn_standard_subset R,mhn_standard_card pos,mhn_standard_fixed R,?_⟩
  intro n S d p D free pp fac le hr
  exact mhn_standard_height D free pp fac pos le hr

theorem mhn_uniform_wide (R : ℕ) (pos : 1≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(13+(44*R+44)/45) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p^2 → 5*elmDistance (padicValNat 2 n) (2*bayWidth d)≤7*R →
        p%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨mhnWide R,mhn_subset _ _,mhn_wide_card pos,?_⟩
  intro n S d p D free pp fac le hr
  exact mhn_wide_height D free pp fac pos le hr

#print axioms mhn_standard_subset
#print axioms mhn_standard_fixed
#print axioms mhn_standard_card
#print axioms mhn_wide_card
#print axioms mhn_standard_rate
#print axioms mhn_wide_rate
#print axioms mhn_at_128
#print axioms mhn_at_256
#print axioms mhn_uniform
#print axioms mhn_uniform_wide

end FiveSeedForest
