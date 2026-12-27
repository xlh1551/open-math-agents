import XanthorhizaRates
import XanthorhizaWindow
import XanthorhizaPoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem xrh_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r L m t b : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p*r →
        XrhWindow (padicValNat 2 n) (bayWidth d) p r L m t b →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := xrh_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d p r L m t b H free pp fac win clear
  exact xrh_window (ok n S d H free clear) pp fac win

theorem xrh_examples :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r : ℕ), Data n S → CamelliaFree n S d →
        padicValNat 2 n<2*bayWidth d → p.Prime → padicValNat 2 n=p*r →
        ((r+8=3*p ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤209) ∨
         (p%8=1 ∧ r+5=7*(p/2) ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤205) ∨
         (p%8=1 ∧ r=7*(p/2)+1 ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤205)) →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := xrh_at_256
  refine ⟨E,sub,card,?_⟩
  intro n S d p r H free up pp fac win clear
  have pos := pp.pos
  let u := elmDistance (padicValNat 2 n) (2*bayWidth d)
  rcases win with ⟨shift,width⟩|⟨res,shift,width⟩|⟨res,shift,width⟩
  · exact ok n S d p r (p-1) 3 5 2 H free pp fac
      ⟨up,by decide,by decide,u+2*(5-u),Or.inr ⟨by omega,by decide,by omega,rfl⟩,
        Or.inl ⟨rfl,by dsimp [u];omega⟩⟩ clear
  · exact ok n S d p r (p/2) 7 5 2 H free pp fac
      ⟨up,by decide,by decide,u+2*(5-u),Or.inr ⟨shift,by decide,by omega,rfl⟩,
        Or.inr ⟨1,whg_half pp res,by decide,by decide,by dsimp [u];omega⟩⟩ clear
  exact ok n S d p r (p/2) 7 1 2 H free pp fac
    ⟨up,by decide,by decide,u,Or.inl ⟨shift,by decide,by decide,rfl⟩,
      Or.inr ⟨1,whg_half pp res,by decide,by decide,by dsimp [u];omega⟩⟩ clear

#print axioms xrh_at_256
#print axioms xrh_examples

end FiveSeedForest
