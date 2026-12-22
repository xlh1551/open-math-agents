import LindenLimit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem linden_divisor (A : IvyInput e) (high : 2^s≤e) (scale : 2^8733*(2*L+2)^15≤s^32)
    (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (upper : e<2*c) :
    L*2^c<elmDistance d (2^c)^2 := by
  have large := linden_large high upper scale
  by_cases far : 2^c≤2*elmDistance d (2^c)
  · exact hazel_far large far
  have near : 2^c<2*d := by unfold elmDistance at far;omega
  have le : c≤e := by
    by_contra! gt
    have wide := Nat.pow_le_pow_right (by decide : 0<2) (show e+1≤c by omega)
    rw [pow_succ] at wide
    omega
  obtain ⟨f,df⟩ := dv
  have other : 1<f := by
    rw [df] at proper
    exact lt_of_not_ge (fun h => proper.not_ge ((Nat.mul_le_mul_left _ h).trans (mul_one _).le))
  obtain ⟨q,nine,first,second,side⟩ := A d f (e-c) c big other df.symm (by omega) (by omega)
  have grow : 2*L+2<q := by
    by_contra! small
    have cap := linden_limit nine second side high
    exact cap.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 15)).trans scale)
  exact hazel_close near (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) first grow

theorem linden_forest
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
      IvyInput (padicValNat 2 n) ∧
      ∀d c L s : ℕ,2^s≤padicValNat 2 n → 2^8733*(2*L+2)^15≤s^32 →
        1<d → d∣2^padicValNat 2 n+1 → d<2^padicValNat 2 n+1 → padicValNat 2 n<2*c →
        L*2^c<elmDistance d (2^c)^2 := by
  intro anchorData CedarFree FirSmall OakPath yew_uniform larch_linear oak_pair willow_forbid
    willow_member willow_step fir_phase avoid
  obtain ⟨b,done⟩ := ivy_input Data oddCost sourceForest elmTree cedarWidth cedarHeight
    branchCost hueMersenne basinRoots braidCuts BirchAlternative k yew_uniform larch_linear
    oak_pair willow_forbid willow_member willow_step fir_phase avoid
  refine ⟨b,?_⟩
  intro n S A high
  have input := done n S A high
  exact ⟨input,fun _ _ _ _ => linden_divisor input⟩

#print axioms linden_divisor
#print axioms linden_forest

end FiveSeedForest
