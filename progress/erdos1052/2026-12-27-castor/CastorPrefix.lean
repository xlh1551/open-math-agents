import CastorGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n v w p : ℕ} {S : Finset ℕ}

theorem ctl_plain {J : Finset ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (mode : (w = 2 ∧ 17 ∈ J) ∨ (w = 1 ∧ 2^50 ≤ crdPower n 17))
    (mem : p ∈ crdOutside n S \ J) (below : crdPower n p < 2^50) :
    p ∉ S ∧ crdPower n p = p ∧ p.Prime ∧ p%6 = 1 := by
  obtain ⟨po, miss⟩ := mem_sdiff.mp mem
  refine csr_plain D large cost po ?_ below
  rintro rfl
  rcases mode with h|h
  · exact miss h.2
  exact below.not_ge h.2

theorem ctl_prefix {J : Finset ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (mode : (w = 2 ∧ 17 ∈ J) ∨ (w = 1 ∧ 2^50 ≤ crdPower n 17))
    (sub : J ⊆ crdOutside n S) (small : ∀ p ∈ J, crdPower n p < 2^50)
    (pay : 2^v ∣ ∏ p ∈ J, (crdPower n p+1)) :
    let T := sourceForest n S 2
    let W := crdOutside n S \ J
    let m := padicValNat 2 n+1-charge T 2
    let a := aubOdd S T * ∏ p ∈ J, (crdPower n p+1)
    let b := 2^m * ∏ p ∈ J, crdPower n p
    v+10 ≤ m+w ∧ a < b ∧
      ((b-a)*(2^50+1) ≤ 19*b ∨
        ∃ q ∈ W, (∀ p ∈ W, crdPower n q ≤ crdPower n p) ∧
          crdPower n q < 2^50 ∧ a*(crdPower n q+1) ≤ b*crdPower n q ∧
          ((b-a)*(2^50+1)-19*b)*(crdPower n q+1) ≤ (m-v+w-10)*b*(2^50+1) ∧
          crdPower n q+1 ∣ 2^m * ((∏ s ∈ S, crdPower n s) * ∏ p ∈ J \ S, p) ∧
          q ∉ S ∧ crdPower n q = q ∧ q.Prime ∧ q%6 = 1) := by
  intro T W m a b
  have count : v+W.card ≤ m := crl_budget D sub pay
  have cap : m ≤ 19 := crs_three D cost
  have off : w ≤ 2 := by rcases mode with h|h <;> omega
  have many := ctl_many D large cost mode small
  have room : 10-w ≤ W.card := many.trans (card_le_card (filter_subset _ _))
  obtain ⟨pos, eq⟩ := crl_prefix D sub
  obtain ⟨lt, near|more⟩ := ctl_gap W (crdPower n)
    (fun p h => crd_pos n (mem_sdiff.mp h).1) pos eq
    (show W.card ≤ m-v by omega) (by omega) off many
  · exact ⟨by omega, lt, Or.inl near⟩
  obtain ⟨q, mem, low, below, left, right⟩ := more
  exact ⟨by omega, lt, Or.inr ⟨q, mem, low, below, left, right,
    crl_support D sub mem low, ctl_plain D large cost mode mem below⟩⟩

#print axioms ctl_plain
#print axioms ctl_prefix

end FiveSeedForest
