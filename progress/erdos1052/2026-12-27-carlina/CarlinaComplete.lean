import CarlinaTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q m v A B d : ℕ} {S : Finset ℕ}

-- Any prefix of small terms leaves a positive gap.  Either the gap is small
-- enough for the large terms alone, or another admissible term is forced.
theorem crl_complete {J : Finset ℕ} (D : Data n S)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s)
    (sub : J ⊆ crdOutside n S) (small : ∀ p ∈ J, crdPower n p < 2^50)
    (pay : 2^v ∣ ∏ p ∈ J, (crdPower n p+1)) :
    let T := sourceForest n S 2
    let W := crdOutside n S \ J
    let m := padicValNat 2 n+1-charge T 2
    let a := aubOdd S T * ∏ p ∈ J, (crdPower n p+1)
    let b := 2^m * ∏ p ∈ J, crdPower n p
    v+8+(if 11 ∈ J then 0 else 1) ≤ m ∧ a < b ∧
      ((b-a)*(2^50+1) ≤ 19*b ∨
        ∃ q ∈ W, (∀ p ∈ W, crdPower n q ≤ crdPower n p) ∧
          crdPower n q < 2^50 ∧ a*(crdPower n q+1) ≤ b*crdPower n q ∧
          ((b-a)*(2^50+1)-19*b)*(crdPower n q+1) ≤ (m-v-8)*b*(2^50+1) ∧
          crdPower n q+1 ∣ 2^m * ((∏ s ∈ S, crdPower n s) * ∏ p ∈ J \ S, p) ∧
          ((q = 11 ∧ ∃ k : ℕ, 0 < k ∧ crdPower n q = 121^k) ∨
            (q ∉ S ∧ crdPower n q = q ∧ q.Prime ∧ q%6 = 1))) := by
  intro T W m a b
  have count : v+W.card ≤ m := crl_budget D sub pay
  have cap : m ≤ 19 := crs_three D cost
  obtain ⟨many, room⟩ := crl_room D cost high small
  change 8+(if 11 ∈ J then 0 else 1) ≤ W.card at room
  obtain ⟨pos, eq⟩ := crl_prefix D sub
  obtain ⟨lt, near|more⟩ := crl_gap W (crdPower n)
    (fun p h => crd_pos n (mem_sdiff.mp h).1) pos eq
    (show W.card ≤ m-v by omega) (by omega) many
  · exact ⟨by omega, lt, Or.inl near⟩
  obtain ⟨q, mem, low, below, left, right⟩ := more
  exact ⟨by omega, lt, Or.inr ⟨q, mem, low, below, left, right,
    crl_support D sub mem low, crl_class D high (mem_sdiff.mp mem).1 below⟩⟩

#print axioms crl_complete

end FiveSeedForest
