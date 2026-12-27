import WahlenbergiaRates
import WahlenbergiaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem whg_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r D L m t b : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p*r → WhgPeriod p D L → m<2^(b+1) → D<2^(b+1) →
        t<2^(b+1) → 1≤b → WhgWindow (padicValNat 2 n) (bayWidth d) L r m t b →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := whg_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d p r D L m t b H free pp fac per mb db tb bb win clear
  exact whg_window (ok n S d H free clear) pp fac per mb db tb bb win

theorem whg_examples :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p*r →
        ((p%8=1 ∧ r=5*(p/2)+7 ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤205) ∨
         (p%8=1 ∧ r+5=7*(p/2) ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤195) ∨
         (∃ L : ℕ, Even L ∧ p=6*L+1 ∧ 2^L ≡ 1 [MOD p] ∧ r=19*L+7 ∧
           elmDistance (padicValNat 2 n) (2*bayWidth d)≤191)) →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := whg_at_256
  refine ⟨E,sub,card,?_⟩
  intro n S d p r H free pp fac win clear
  rcases win with ⟨res,shift,width⟩|⟨res,shift,width⟩|⟨L,el,pm,pow,shift,width⟩
  · exact ok n S d p r 1 (p/2) 5 7 2 H free pp fac (whg_half pp res)
      (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨shift,by decide,by omega,by decide,Or.inr (by omega)⟩) clear
  · exact ok n S d p r 1 (p/2) 7 5 2 H free pp fac (whg_half pp res)
      (by decide) (by decide) (by decide) (by decide)
      (Or.inr ⟨shift,by decide,by omega,by omega⟩) clear
  have per : WhgPeriod p 3 L := ⟨⟨1,rfl⟩,el,pm,pow⟩
  exact ok n S d p r 3 L 19 7 4 H free pp fac per
    (by decide) (by decide) (by decide) (by decide)
    (Or.inl ⟨shift,by decide,by omega,by decide,Or.inr (by omega)⟩) clear

#print axioms whg_at_256
#print axioms whg_examples

end FiveSeedForest
