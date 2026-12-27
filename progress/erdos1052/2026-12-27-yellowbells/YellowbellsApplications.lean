import YellowbellsRates
import YellowbellsWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def YblSignedWindow (e j p r L m t b : ℕ) : Prop :=
  YblWindow e j p r L m t b ∨ XrhWindow e j p r L m t b ∨
  (m<2^(b+1) ∧ t<2^(b+1) ∧
    ((L=p-1 ∧ VlsWindow e j p r m t b) ∨
     (∃ D, WhgPeriod p D L ∧ D<2^(b+1) ∧ 1≤b ∧ WhgWindow e j L r m t b)))

theorem ybl_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r L m t b : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p*r →
        YblSignedWindow (padicValNat 2 n) (bayWidth d) p r L m t b →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := ybl_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d p r L m t b H free pp fac win clear
  have bound := ok n S d H free clear
  rcases win with pos|up|⟨mb,tb,per⟩
  · exact ybl_window bound pp fac pos
  · exact xrh_window bound.1 pp fac up
  rcases per with ⟨_,hit⟩|⟨D,per,db,bb,hit⟩
  · exact vls_window bound.1.1.1 pp fac mb tb hit
  exact whg_window bound.1.1 pp fac per mb db tb bb hit

theorem ybl_examples :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p*r →
        ((r=5*(p-1)+3 ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤209) ∨
         (r=9*(p-1)+5 ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤204) ∨
         (p%8=1 ∧ r=7*(p/2)+1 ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤205)) →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,ok⟩ := ybl_at_256
  refine ⟨E,sub,card,?_⟩
  intro n S d p r H free pp fac win clear
  rcases win with ⟨shift,width⟩|⟨shift,width⟩|⟨res,shift,width⟩
  · exact ok n S d p r (p-1) 5 3 2 H free pp fac
      (Or.inl ⟨by decide,by decide,shift,by decide,
        Or.inl ⟨rfl,by omega,by decide,Or.inr (by omega)⟩⟩) clear
  · exact ok n S d p r (p-1) 9 5 3 H free pp fac
      (Or.inl ⟨by decide,by decide,shift,by decide,
        Or.inl ⟨rfl,by omega,by decide,Or.inr (by omega)⟩⟩) clear
  exact ok n S d p r (p/2) 7 1 2 H free pp fac
    (Or.inl ⟨by decide,by decide,shift,by decide,
      Or.inr ⟨1,whg_half pp res,by decide,by decide,by omega,by decide,Or.inr (by omega)⟩⟩) clear

#print axioms ybl_at_256
#print axioms ybl_examples

end FiveSeedForest
