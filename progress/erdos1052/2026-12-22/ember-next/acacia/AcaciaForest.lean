import AcaciaDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem acacia_forest
    (Data : ℕ → Finset ℕ → Prop)
    (oddCost : Finset ℕ → Finset ℕ → ℕ)
    (sourceForest elmTree : ℕ → Finset ℕ → ℕ → Finset ℕ)
    (cedarWidth : ℕ → ℕ)
    (BirchAlternative : ℕ → Prop) (k : ℕ) :
  let anchorData (k n : ℕ) (S : Finset ℕ) :=
    Data n S ∧ oddCost S (sourceForest n S 2) ≤ k
  let CedarFree (n : ℕ) (S : Finset ℕ) (d : ℕ) :=
    1<d ∧ d∣2^padicValNat 2 n+1 ∧ ¬3∣d ∧ oddCost S (elmTree n S d)=0
  (¬BirchAlternative k →
    ∃b : ℕ,∀n S d f a c,anchorData k n S → b≤padicValNat 2 n →
      1<d → 1<f → d*f=2^padicValNat 2 n+1 → padicValNat 2 n=a+c → a<c →
      ∃q : ℕ, d+2^(c-a)*f=2*2^c+q ∧ 9≤q ∧
        2^min c (7*c-4*padicValNat 2 n)<8*q^3 ∧
        elmDistance d (2^c)^2+2^(c-a)=d*q ∧
        2^(c-a)*elmDistance f (2^a)^2+1=f*q ∧
        9*2^c+16≤(elmDistance d (2^c)+5)^2) →
  (¬BirchAlternative k →
    ∃b : ℕ,∀n S d f a c q,anchorData k n S → b≤padicValNat 2 n →
      1<d → 1<f → d*f=2^padicValNat 2 n+1 → padicValNat 2 n=a+c → a<c →
      d+2^(c-a)*f=2*2^c+q → 100*q<padicValNat 2 n →
      3∣d ∧ CedarFree n S f ∧ a=cedarWidth f ∧ padicValNat 2 n≤4*2^(c-a)+q+4) →
  ¬BirchAlternative k →
    ∃b : ℕ,∀n S,anchorData k n S → b≤padicValNat 2 n →
      AcaciaInput (padicValNat 2 n) ∧
      ∀d c L : ℕ,100*(2*L+2)<padicValNat 2 n →
        4*(2*L+2)^2+(2*L+2)+4<padicValNat 2 n →
        1<d → d∣2^padicValNat 2 n+1 → d<2^padicValNat 2 n+1 → padicValNat 2 n<2*c →
        L*2^c<elmDistance d (2^c)^2 := by
  intro anchorData CedarFree yew_uniform larch_linear avoid
  obtain ⟨b,Y⟩ := yew_uniform avoid
  obtain ⟨l,L⟩ := larch_linear avoid
  refine ⟨max b l,?_⟩
  intro n S A high
  suffices input : AcaciaInput (padicValNat 2 n) from
    ⟨input, fun _ _ _ => acacia_divisor input⟩
  intro d f a c big large df split lt
  obtain ⟨q,eq,nine,_,first,second,_⟩ := Y n S d f a c A (by omega) big large df split lt
  refine ⟨q,by omega,first,second,?_⟩
  intro cap
  exact (L n S d f a c q A (by omega) big large df split lt eq cap).2.2.2

#print axioms acacia_forest

end FiveSeedForest
