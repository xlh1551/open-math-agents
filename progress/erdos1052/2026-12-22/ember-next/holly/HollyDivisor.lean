import HollyCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem holly_divisor (A : AspenInput e) (width : 2*L+2≤2^(3*t))
    (high : 2^(1041*7^t*(2*L+2))≤e)
    (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (upper : e<2*c) :
    L*2^c<elmDistance d (2^c)^2 := by
  have large : 4*L<2^c := by
    have mult := Nat.mul_le_mul_right (2*L+2)
      (show 1041≤1041*7^t from Nat.le_mul_of_pos_right _ (by positivity))
    have := Nat.lt_two_pow_self (n:=1041*7^t*(2*L+2))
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
  obtain ⟨q,nine,first,second,side⟩ := A d f (e-c) c big other df.symm (by omega) (by omega)
  have grow : 2*L+2<q := by
    by_contra! small
    have cap := holly_limit nine (small.trans width) second side
    exact cap.not_ge ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (1041*7^t) small)).trans high)
  exact hazel_close near (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) first grow

theorem holly_best (A : AspenInput e) (width : 2*L+2≤2^(3*t))
    (high : 2^(min (1029*(2*L+2)^2) (1041*7^t*(2*L+2)))≤e)
    (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (upper : e<2*c) :
    L*2^c<elmDistance d (2^c)^2 := by
  rcases le_total (1029*(2*L+2)^2) (1041*7^t*(2*L+2)) with h|h
  · rw [min_eq_left h] at high
    exact beech_divisor A high big dv proper upper
  rw [min_eq_right h] at high
  exact holly_divisor A width high big dv proper upper

theorem holly_forest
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
      ∀d c L t : ℕ,2*L+2≤2^(3*t) →
        2^(min (1029*(2*L+2)^2) (1041*7^t*(2*L+2)))≤padicValNat 2 n →
        1<d → d∣2^padicValNat 2 n+1 → d<2^padicValNat 2 n+1 → padicValNat 2 n<2*c →
        L*2^c<elmDistance d (2^c)^2 := by
  intro anchorData CedarFree OakPath yew_uniform larch_linear oak_pair willow_forbid avoid
  obtain ⟨b,done⟩ := aspen_forest Data oddCost sourceForest elmTree cedarWidth cedarHeight
    hueMersenne basinRoots braidCuts BirchAlternative k yew_uniform larch_linear oak_pair willow_forbid avoid
  refine ⟨b,?_⟩
  intro n S A high
  have input := (done n S A high).1
  exact ⟨input,fun _ _ _ _ => holly_best input⟩

#print axioms holly_divisor
#print axioms holly_best
#print axioms holly_forest

end FiveSeedForest
