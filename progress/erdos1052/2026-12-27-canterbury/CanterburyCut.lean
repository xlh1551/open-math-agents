import CanterburyFour

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n e a b c d p v K L A : ℕ} {S : Finset ℕ}

-- Remove one prime from the least divisor above the cutoff. What
-- remains is a small divisor c. No coprimality is needed at the cut.
theorem ctb_cut (ep : 0 < e) (dp : 1 ≤ d) :
    ∃ c E : ℕ, c ∣ e ∧ c < 15*d ∧
      (E = 1 ∨ ∃ b : ℕ, e = b*E ∧ cltCut d ≤ b) ∧
      e.divisors.card ≤ 2*c.divisors.card*E.divisors.card := by
  have room : cltCut d ≤ 15*d := by unfold cltCut; omega
  by_cases large : cltCut d ≤ e
  · let T := e.divisors.filter fun x => cltCut d ≤ x
    have ne : T.Nonempty :=
      ⟨e, mem_filter.mpr ⟨Nat.mem_divisors_self e ep.ne', large⟩⟩
    let b := T.min' ne
    have mb : b ∈ T := min'_mem T ne
    obtain ⟨hit, hi⟩ := mem_filter.mp mb
    have db := (Nat.mem_divisors.mp hit).1
    obtain ⟨E, eq⟩ := db
    have bp : 1 < b := by unfold cltCut at hi; omega
    have pp := Nat.minFac_prime bp.ne'
    obtain ⟨c, fac⟩ := Nat.minFac_dvd b
    have dc : c ∣ b := by rw [fac]; exact dvd_mul_left _ _
    have de : c ∣ e := dc.trans (Nat.mem_divisors.mp hit).1
    have cp := Nat.pos_of_dvd_of_pos de ep
    have less : c < b := calc
      c = 1*c := (one_mul c).symm
      _ < b.minFac*c := Nat.mul_lt_mul_of_pos_right pp.one_lt cp
      _ = b := fac.symm
    have small : c < cltCut d := by
      by_contra! bad
      have mc : c ∈ T := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨de, ep.ne'⟩, bad⟩
      exact less.not_ge (min'_le _ _ mc)
    have pair : b.divisors.card ≤ 2*c.divisors.card := by
      have bound := ctb_submul pp.pos cp
      have out : 1 ∉ ({b.minFac}:Finset ℕ) := fun h => pp.ne_one (mem_singleton.mp h).symm
      rw [pp.divisors, card_insert_of_notMem out, card_singleton] at bound
      rw [fac]
      exact bound
    refine ⟨c, E, de, small.trans_le room, .inr ⟨b, eq, hi⟩, ?_⟩
    have pos : 0 < E := Nat.pos_of_dvd_of_pos
      (show E ∣ e by rw [eq]; exact dvd_mul_left _ _) ep
    rw [eq]
    exact (ctb_submul (show 0 < b by omega) pos).trans (Nat.mul_le_mul_right _ pair)
  refine ⟨e, 1, dvd_refl e, by omega, .inl rfl, ?_⟩
  rw [Nat.divisors_one, card_singleton, mul_one]
  omega

#print axioms ctb_cut

end FiveSeedForest
