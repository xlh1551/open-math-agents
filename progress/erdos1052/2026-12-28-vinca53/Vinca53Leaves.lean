import Vinca53Series

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n m : ℕ} {S W A : Finset ℕ}

/-- Every odd prime in the remaining shifts is either internal to W
or in the available pool A. Each such prime has only one occurrence. -/
def vncRoom (W A : Finset ℕ) : Prop :=
  ∀ r ∈ W, ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ r+1 →
    (p ∈ W ∨ p ∈ A) ∧ ¬p^2 ∣ r+1 ∧ ∀ t ∈ W, p ∣ t+1 → t = r

def vncOdd (r : ℕ) : Prop := ∃ p ∈ (r+1).primeFactors, p ≠ 2

noncomputable def vncPaid (W : Finset ℕ) : Finset ℕ :=
  (arn_terminals W).filter vncOdd

theorem vnc_count (room : vncRoom W A) : (vncPaid W).card ≤ A.card := by
  have existsOdd (r : ℕ) (rm : r ∈ vncPaid W) :
      ∃ p : ℕ, p ∈ A ∧ p ∣ r+1 ∧ ∀ t ∈ W, p ∣ t+1 → t = r := by
    obtain ⟨leaf, p, pm, ne⟩ := mem_filter.mp rm
    obtain ⟨hit, out⟩ := mem_filter.mp leaf
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp pm
    obtain ⟨wherep, _, unique⟩ := room r hit p pr ne dv
    exact ⟨p, wherep.resolve_left (fun mem => out p mem dv), dv, unique⟩
  let f (r : ℕ) := if h : r ∈ vncPaid W then (existsOdd r h).choose else 0
  have spec (r : ℕ) (h : r ∈ vncPaid W) :
      f r ∈ A ∧ f r ∣ r+1 ∧ ∀ t ∈ W, f r ∣ t+1 → t = r := by
    simpa only [f, dif_pos h] using (existsOdd r h).choose_spec
  apply card_le_card_of_injOn f
  · intro r rm
    exact (spec r rm).1
  intro r rm t tm eq
  have dv := (spec r rm).2.1
  rw [eq] at dv
  exact (spec t tm).2.2 r (mem_filter.mp (mem_filter.mp rm).1).1 dv

theorem vnc_free (sub : W ⊆ ordinary n S) :
    ∀ r ∈ arn_terminals W \ vncPaid W, ∃ i : ℕ, r+1 = 2^i := by
  intro r rm
  obtain ⟨leaf, miss⟩ := mem_sdiff.mp rm
  obtain ⟨pm, ne, _⟩ := mem_filter.mp (sub (mem_filter.mp leaf).1)
  have even := even_iff_two_dvd.mp
    ((Nat.prime_of_mem_primeFactors pm).odd_of_ne_two ne).add_one
  have single : (r+1).primeFactors = {2} := by
    ext p
    constructor
    · intro hit
      apply mem_singleton.mpr
      by_contra bad
      exact miss (mem_filter.mpr ⟨leaf, p, hit, bad⟩)
    intro h
    rw [mem_singleton.mp h]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even, Nat.succ_ne_zero _⟩
  refine ⟨(r+1).factorization 2, ?_⟩
  have idn := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero r)
  rwa [single, prod_singleton] at idn

theorem vnc_paid (room : vncRoom W A) (lo : 1 < m) (size : ∀ r ∈ W, m ≤ r) :
    (∑ r ∈ vncPaid W, arn_weight r) ≤ A.card * arn_weight m := by
  calc
    _ ≤ ∑ _ ∈ vncPaid W, arn_weight m := sum_le_sum fun r rm =>
      vnc_mono lo (size r (mem_filter.mp (mem_filter.mp rm).1).1)
    _ = (vncPaid W).card * arn_weight m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast vnc_count room) (vnc_nonneg lo)

#print axioms vnc_count
#print axioms vnc_free
#print axioms vnc_paid

end FiveSeedForest
