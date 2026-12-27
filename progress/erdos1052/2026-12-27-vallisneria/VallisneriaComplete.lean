import VallisneriaRates
import VallisneriaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem vls_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r m t b : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p*r → m<2^(b+1) → t<2^(b+1) →
        VlsWindow (padicValNat 2 n) (bayWidth d) p r m t b →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := vls_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d p r m t b D free pp fac mb tb win clear
  exact vls_window (ok n S d D free clear) pp fac mb tb win

theorem vls_examples :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p*r → (r+12=19*p ∨ r+8=3*p) →
        elmDistance (padicValNat 2 n) (2*bayWidth d)≤199 →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := vls_at_256
  refine ⟨E,sub,card,?_⟩
  intro n S d p r D free pp fac shape width clear
  have pos := pp.pos
  rcases shape with hr|hr
  · exact ok n S d p r 19 7 4 D free pp fac (by decide) (by decide)
      (Or.inl ⟨by omega,by decide,by omega,by decide,Or.inr (by omega)⟩) clear
  exact ok n S d p r 3 5 2 D free pp fac (by decide) (by decide)
    (Or.inr ⟨by omega,by decide,by omega,by omega⟩) clear

#print axioms vls_at_256
#print axioms vls_examples

end FiveSeedForest
