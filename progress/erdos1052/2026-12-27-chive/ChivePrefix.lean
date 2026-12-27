import ChiveGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

variable {v w : ℕ}

theorem chi_prefix {J : Finset ℕ} (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 4)
    (off : w ≤ 4)
    (many : 10-w ≤ ((crdOutside n S \ J).filter fun p => 2^50 ≤ crdPower n p).card)
    (plain : ∀ p ∈ crdOutside n S \ J, crdPower n p < 2^50 → p ∉ S)
    (sub : J ⊆ crdOutside n S)
    (pay : 2^v ∣ ∏ p ∈ J, (crdPower n p+1)) :
    let T := sourceForest n S 2
    let W := crdOutside n S \ J
    let m := padicValNat 2 n+1-charge T 2
    let a := aubOdd S T * ∏ p ∈ J, (crdPower n p+1)
    let b := 2^m * ∏ p ∈ J, crdPower n p
    v+10 ≤ m+w ∧ a < b ∧
      ((b-a)*(2^50+1) ≤ 26*b ∨
        ∃ q ∈ W, (∀ p ∈ W, crdPower n q ≤ crdPower n p) ∧
          crdPower n q < 2^50 ∧ a*(crdPower n q+1) ≤ b*crdPower n q ∧
          ((b-a)*(2^50+1)-26*b)*(crdPower n q+1) ≤ (m-v+w-10)*b*(2^50+1) ∧
          crdPower n q+1 ∣ 2^m * ((∏ s ∈ S, crdPower n s) * ∏ p ∈ J \ S, p) ∧
          q ∉ S ∧ crdPower n q = q ∧ q.Prime ∧ q%6 = 1) := by
  intro T W m a b
  have count : v+W.card ≤ m := crl_budget D sub pay
  have cap : m ≤ 25 := chv_cap D cost
  have room : 10-w ≤ W.card := many.trans (card_le_card (filter_subset _ _))
  obtain ⟨pos, eq⟩ := crl_prefix D sub
  obtain ⟨lt, near|more⟩ := chi_estimate W (crdPower n)
    (fun p h => crd_pos n (mem_sdiff.mp h).1) pos eq
    (show W.card ≤ m-v by omega) (by omega) off many
  · exact ⟨by omega, lt, Or.inl near⟩
  obtain ⟨q, mem, low, below, left, right⟩ := more
  exact ⟨by omega, lt, Or.inr ⟨q, mem, low, below, left, right,
    crl_support D sub mem low, plain q mem below,
    crl_plain D (mem_sdiff.mp mem).1 (plain q mem below)⟩⟩

#print axioms chi_prefix

end FiveSeedForest
