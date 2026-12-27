import UrospermumDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem uro_standard_rate (large : 9*(b+32)≤2*R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ 2^b*E.card≤2^(R-1) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        UroRange (23*R/5) R (14*R/5) (R/2) (3*R) ((7*R+9)/10) (2*R/5) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := uro_uniform R (by omega)
  refine ⟨E,sub,(Nat.mul_le_mul_left _ card).trans ?_,ok⟩
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem uro_wide_rate (large : 45*(b+32)≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ 2^b*E.card≤2^(R-1) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        UroRange (141*R/25) (7*R/5) (88*R/25) (7*R/10) (93*R/25) ((9*R+9)/10) (3*R/5) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := uro_uniform_wide R (by omega)
  refine ⟨E,sub,(Nat.mul_le_mul_left _ card).trans ?_,ok⟩
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem uro_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p*r → 1<r → r<2^55 → 2*bayWidth d≤padicValNat 2 n →
        max (elmDistance (padicValNat 2 n) (2*bayWidth d)) r+Nat.log 2 r≤Nat.log 2 p+102 →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,h⟩ := uro_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d p r D free pp fac proper bound low win clear
  have b := Nat.log_lt_of_lt_pow (by omega : r≠0) bound
  have fam : UroFamily 102 (padicValNat 2 n) (bayWidth d) :=
    ⟨p,r,pp,fac,proper,by omega,by omega,by omega,Or.inl low⟩
  exact h n S d D free (Or.inr fam) clear

theorem uro_cofactor_49 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p*49 → 2*bayWidth d≤padicValNat 2 n →
        elmDistance (padicValNat 2 n) (2*bayWidth d)≤Nat.log 2 p+97 →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,h⟩ := uro_at_256
  refine ⟨E,sub,card,?_⟩
  intro n S d p D free pp fac low win clear
  apply h n S d p 49 D free pp fac (by decide) (by decide) low _ clear
  rw [show Nat.log 2 49=5 by decide]
  omega

#print axioms uro_standard_rate
#print axioms uro_wide_rate
#print axioms uro_at_256
#print axioms uro_cofactor_49

end FiveSeedForest
