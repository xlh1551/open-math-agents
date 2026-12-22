import ValerianBelow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

open FiveNoFive FiveSuccessorCatalog

theorem valerian_near (B b : ℕ) :
    ∃ a₀ : ℕ, ∀ (a e d A : ℕ), a₀≤a → PoppyBad e d → e.Prime →
      1≤A → A≤B → A*2^a≤e+B → e≤A*2^a+B →
      2*bayWidth d+Nat.log 2 e+b≤e := by
  obtain ⟨a₁,below⟩ := valerian_below B b
  refine ⟨max a₁ (max (B+1) (2^((5*(b+B)+472)/18))),?_⟩
  intro a e d A high bad ep ap am left right
  obtain ⟨old,more⟩ := max_le_iff.mp high
  obtain ⟨big,large⟩ := max_le_iff.mp more
  by_cases above : A*2^a≤e
  · exact valerian_above bad ep ap am above right big large
  exact below a e d A (A*2^a-e) old bad ep ap am (by omega) (by omega) (by omega)

theorem valerian_height (B b : ℕ) :
    ∃ a₀ : ℕ, ∀ (a A n d : ℕ) (S : Finset ℕ), a₀≤a → Data n S → CamelliaFree n S d →
      (padicValNat 2 n).Prime → 1≤A → A≤B → A*2^a≤padicValNat 2 n+B →
      padicValNat 2 n≤A*2^a+B →
      padicValNat 2 n<2*bayWidth d+Nat.log 2 (padicValNat 2 n)+b →
      4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨a₀,near⟩ := valerian_near B b
  refine ⟨a₀,?_⟩
  intro a A n d S high D free ep ap am left right width
  by_contra! fail
  exact width.not_ge (near a _ d A high ⟨n,S,D,free,rfl,fail⟩ ep ap am left right)

#print axioms valerian_near
#print axioms valerian_height

end FiveSeedForest
