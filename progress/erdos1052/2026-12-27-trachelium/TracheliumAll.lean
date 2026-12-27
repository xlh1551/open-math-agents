import TracheliumDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem tcl_standard_rate (large : 9*(b+32)≤2*R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ 2^b*E.card≤2^(R-1) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        TclRange (23*R/5) R (14*R/5) (R/2) (3*R) ((7*R+9)/10) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := tcl_uniform R (by omega)
  refine ⟨E,sub,(Nat.mul_le_mul_left _ card).trans ?_,ok⟩
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tcl_wide_rate (large : 45*(b+32)≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ 2^b*E.card≤2^(R-1) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        TclRange (141*R/25) (7*R/5) (88*R/25) (7*R/10) (93*R/25) ((9*R+9)/10) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := tcl_uniform_wide R (by omega)
  refine ⟨E,sub,(Nat.mul_le_mul_left _ card).trans ?_,ok⟩
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tcl_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r m g : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → r.Prime → 1≤m → r=m*p+g → 0<g → padicValNat 2 n=p*r →
        elmDistance (padicValNat 2 n) (2*bayWidth d)≤256 →
        (elmDistance (padicValNat 2 n) (2*bayWidth d)+(m+g-1)≤768 ∨
          (2*bayWidth d≤padicValNat 2 n ∧ m+g-1≤768)) →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,h⟩ := tcl_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d p r m g D free pp rp ml gap gp fac le win clear
  exact h n S d D free (tcl_all_range ml ⟨le,p,r,g,pp,rp,fac,gap,gp,win⟩) clear

#print axioms tcl_standard_rate
#print axioms tcl_wide_rate
#print axioms tcl_at_256

end FiveSeedForest
