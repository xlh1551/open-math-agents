import BeechPattern

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem beech_limit (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (side : 100*q<e → e≤4*2^u+q+4 ∧
      ∀b v : ℕ,f ≡ b [MOD 8*2^v] → 2*2^v≤b → b<3*2^v → False) :
    e<2^(1029*q^2) := by
  have sz : 9*q≤q^2 := by rw [sq];exact Nat.mul_le_mul_right _ nine
  have width := Nat.lt_two_pow_self (n:=1028*q^2)
  have room := Nat.pow_le_pow_right (by decide : 0<2) (show 1028*q^2+3≤1029*q^2 by omega)
  rw [pow_add _ _ 3] at room
  by_cases big : 100*q<e
  · obtain ⟨fit,no⟩ := side big
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (beech_gap nine eq no).le
    omega
  omega

theorem beech_uniform (A : AspenInput e) (big : 1<d) (large : 1<f)
    (df : d*f=2^e+1) (split : e=a+c) (lt : a<c) :
    ∃q : ℕ, d+2^(c-a)*f=2*2^c+q ∧ 9≤q ∧ e<2^(1029*q^2) ∧
      elmDistance d (2^c)^2+2^(c-a)=d*q ∧
      2^(c-a)*elmDistance f (2^a)^2+1=f*q := by
  obtain ⟨q,nine,first,second,side⟩ := A d f a c big large df split lt
  obtain ⟨r,eq,link,_⟩ := yew_identity df split lt
  have same := Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (link.symm.trans first)
  subst r
  exact ⟨q,eq,nine,beech_limit nine second side,first,second⟩

theorem beech_divisor (A : AspenInput e) (high : 2^(1029*(2*L+2)^2)≤e)
    (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (upper : e<2*c) :
    L*2^c<elmDistance d (2^c)^2 := by
  have large : 4*L<2^c := by
    have ub := Nat.pow_le_pow_right (by omega : 0<2*L+2) (show 1≤2 by decide)
    rw [pow_one] at ub
    have := Nat.lt_two_pow_self (n:=1029*(2*L+2)^2)
    have := Nat.lt_two_pow_self (n:=c)
    omega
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
  obtain ⟨q,_,_,cap,first,_⟩ := beech_uniform (a:=e-c) (c:=c) A big other df.symm
    (by omega) (by omega)
  have grow : 2*L+2<q := by
    by_contra! small
    exact cap.not_ge ((Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 1029 (Nat.pow_le_pow_left small 2))).trans high)
  exact hazel_close near (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) first grow
theorem beech_forest
    (Data : ℕ → Finset ℕ → Prop)
    (oddCost : Finset ℕ → Finset ℕ → ℕ)
    (sourceForest elmTree : ℕ → Finset ℕ → ℕ → Finset ℕ)
    (cedarWidth cedarHeight : ℕ → ℕ)
    (hueMersenne basinRoots braidCuts : Finset ℕ → Finset ℕ)
    (BirchAlternative : ℕ → Prop) (k : ℕ) :
  let anchorData (k n : ℕ) (S : Finset ℕ) :=
    Data n S ∧ oddCost S (sourceForest n S 2) ≤ k
  let CedarFree (n : ℕ) (S : Finset ℕ) (d : ℕ) :=
    1<d ∧ d∣2^padicValNat 2 n+1 ∧ ¬3∣d ∧ oddCost S (elmTree n S d)=0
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
  ¬BirchAlternative k →
    ∃b : ℕ,∀n S,anchorData k n S → b≤padicValNat 2 n →
      AspenInput (padicValNat 2 n) ∧
      ∀d c L : ℕ,2^(1029*(2*L+2)^2)≤padicValNat 2 n →
        1<d → d∣2^padicValNat 2 n+1 → d<2^padicValNat 2 n+1 → padicValNat 2 n<2*c →
        L*2^c<elmDistance d (2^c)^2 := by
  intro anchorData CedarFree OakPath yew_uniform larch_linear oak_pair willow_forbid avoid
  obtain ⟨b,done⟩ := aspen_forest Data oddCost sourceForest elmTree cedarWidth cedarHeight
    hueMersenne basinRoots braidCuts BirchAlternative k yew_uniform larch_linear oak_pair willow_forbid avoid
  refine ⟨b,?_⟩
  intro n S A high
  have input := (done n S A high).1
  exact ⟨input,fun _ _ _ => beech_divisor input⟩

#print axioms beech_limit
#print axioms beech_uniform
#print axioms beech_divisor
#print axioms beech_forest

end FiveSeedForest
