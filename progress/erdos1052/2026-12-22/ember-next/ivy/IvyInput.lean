import IvyPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem ivy_input
    (Data : ℕ → Finset ℕ → Prop)
    (oddCost : Finset ℕ → Finset ℕ → ℕ)
    (sourceForest elmTree : ℕ → Finset ℕ → ℕ → Finset ℕ)
    (cedarWidth cedarHeight branchCost : ℕ → ℕ)
    (hueMersenne basinRoots braidCuts : Finset ℕ → Finset ℕ)
    (BirchAlternative : ℕ → Prop) (k : ℕ) :
  let anchorData (k n : ℕ) (S : Finset ℕ) :=
    Data n S ∧ oddCost S (sourceForest n S 2) ≤ k
  let CedarFree (n : ℕ) (S : Finset ℕ) (d : ℕ) :=
    1<d ∧ d∣2^padicValNat 2 n+1 ∧ ¬3∣d ∧ oddCost S (elmTree n S d)=0
  let FirSmall (d : ℕ) := (2^cedarWidth d-d)^2<4*2^cedarWidth d
  let OakPath (n : ℕ) (S : Finset ℕ) (p v : ℕ) : Prop :=
    CedarFree n S p ∧ v=cedarWidth p ∧ p.Prime ∧
      hueMersenne (elmTree n S p)={2^cedarHeight p-1} ∧
      basinRoots (elmTree n S p)={p} ∧ braidCuts (elmTree n S p)=∅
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
  (¬BirchAlternative k →
    ∃b : ℕ,∀n S d f a c q,anchorData k n S → b≤padicValNat 2 n →
      1<d → 1<f → d*f=2^padicValNat 2 n+1 → padicValNat 2 n=a+c → a<c →
      d+2^(c-a)*f=2*2^c+q → q<2^(padicValNat 2 n/100) →
      (3∣f ∧ OakPath n S d c ∧ 2^(c-a)<2*q) ∨ (3∣d ∧ OakPath n S f a)) →
  (∀{n d x w : ℕ} {S : Finset ℕ} (_D : Data n S) (_free : CedarFree n S d)
    (_single : hueMersenne (elmTree n S d)={2^cedarHeight d-1})
    (_hit : d ≡ x [MOD 8*2^w]) (_lo : 2*2^w≤x) (_hi : x<3*2^w), False) →
  (∀{n d : ℕ} {S : Finset ℕ},Data n S → CedarFree n S d →
    hueMersenne (elmTree n S d)={2^cedarHeight d-1} → d∈elmTree n S d) →
  (∀{n d p : ℕ} {S : Finset ℕ},Data n S → CedarFree n S d →
    hueMersenne (elmTree n S d)={2^cedarHeight d-1} → p∈elmTree n S d →
      ∃v x : ℕ,p+1=2^v*x ∧ x<p ∧ x%8≠3 ∧ (x=1 ∨ x∈elmTree n S d)) →
  (∀{n d p : ℕ} {S : Finset ℕ},Data n S → CedarFree n S d → FirSmall d →
    p∈elmTree n S d → p%5=1 ∧ branchCost p%4=1) →
  ¬BirchAlternative k →
    ∃b : ℕ,∀n S,anchorData k n S → b≤padicValNat 2 n →
      IvyInput (padicValNat 2 n) := by
  intro anchorData CedarFree FirSmall OakPath yew_uniform larch_linear oak_pair willow_forbid
    willow_member willow_step fir_phase avoid
  obtain ⟨b,Y⟩ := yew_uniform avoid
  obtain ⟨l,L⟩ := larch_linear avoid
  obtain ⟨o,O⟩ := oak_pair avoid
  refine ⟨max b (max l o),?_⟩
  intro n S A high d f a c big large df split lt
  obtain ⟨q,eq,nine,_,first,second,_⟩ := Y n S d f a c A (by omega) big large df split lt
  refine ⟨q,nine,first,second,?_⟩
  intro cap
  obtain ⟨three,_,_,room⟩ := L n S d f a c q A (by omega) big large df split lt eq cap
  have width : q<2^(padicValNat 2 n/100) := by
    have := Nat.lt_two_pow_self (n:=padicValNat 2 n/100)
    omega
  rcases O n S d f a c q A (by omega) big large df split lt eq width with
    ⟨_,path,_⟩|⟨_,path⟩
  · exact (path.1.2.2.1 three).elim
  refine ⟨room,fun _ _ hit lo hi => willow_forbid A.1 path.1 path.2.2.2.1 hit lo hi,?_⟩
  intro scale
  have small : FirSmall f := by
    unfold FirSmall
    rw [←path.2.1]
    exact ivy_small second scale
  exact ivy_path _ (fun p pm => willow_step A.1 path.1 path.2.2.2.1 pm)
    (fun p pm => (fir_phase A.1 path.1 small pm).1)
    (willow_member A.1 path.1 path.2.2.2.1)

#print axioms ivy_input

end FiveSeedForest
