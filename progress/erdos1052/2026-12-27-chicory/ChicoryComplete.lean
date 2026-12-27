import ChicoryChain

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

variable {a b : Bool} {J : Finset ℕ} {p : ℕ}

theorem chc_small (D : Data n S)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17) (sm : p ∈ S)
    (small : crdPower n p < 2^50) :
    (p = 11 ∧ a = true) ∨ (p = 17 ∧ b = true) := by
  by_contra! no
  have mem : p ∈ chcHigh S a b := by
    refine mem_filter.mpr ⟨sm, ?_, ?_⟩
    · intro eq
      simpa using no.1 eq
    · intro eq
      simpa using no.2 eq
  exact small.not_ge ((by decide : (2:ℕ)^50 ≤ 2^1025).trans (chc_high D ha hb mem).2)

theorem chc_floor (D : Data n S) (mem : p ∈ crdOutside n S)
    (out : p ∉ S) (ne : p ≠ 7) :
    7 < crdPower n p ∧
      (7 ∉ crdOutside n S ∨ ¬8 ∣ n.factorization 17 → 30 < crdPower n p) := by
  obtain ⟨same, pr, res⟩ := crl_plain D mem out
  have lo := pr.two_le
  refine ⟨by omega, ?_⟩
  intro sharp
  have thirteen : p ≠ 13 := by
    intro eq
    rcases sharp with miss|bad
    · exact miss (ctn_force D (by norm_num : Nat.Prime 7)
        (by decide) mem (by rw [same, eq]; decide))
    exact (chc_exception D bad).2.2.2
      (eq ▸ Nat.dvd_of_mem_primeFactors (mem_sdiff.mp mem).1)
  have nineteen : p ≠ 19 := by
    rintro rfl
    exact out (by rcases D.shape with e|e <;> rw [e] <;> decide)
  have twentyfive : p ≠ 25 := by rintro rfl; norm_num at pr
  omega

-- A prefix containing the small exceptions leaves only ordinary small
-- powers. All large entries lie outside the prefix.
theorem chc_complete (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 4)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17)
    (small : ∀ p ∈ J, crdPower n p < 2^50)
    (first : a = true → crdPower n 11 < 2^50 → 11 ∈ J)
    (second : b = true → crdPower n 17 < 2^50 → 17 ∈ J) :
    10 - chcOff a b ≤ ((crdOutside n S \ J).filter fun q => 2^50 ≤ crdPower n q).card ∧
      ∀ q ∈ crdOutside n S \ J, crdPower n q < 2^50 → q ∉ S := by
  constructor
  · apply (chc_slots D cost ha hb).trans
    apply card_le_card
    intro p h
    obtain ⟨pm, tall⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨pm, fun m => tall.not_gt (small p m)⟩, tall⟩
  intro q h low sm
  apply (mem_sdiff.mp h).2
  rcases chc_small D ha hb sm low with ⟨rfl, eq⟩ | ⟨rfl, eq⟩
  · exact first eq low
  exact second eq low

#print axioms chc_small
#print axioms chc_floor
#print axioms chc_complete

end FiveSeedForest
