import CloverSplit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

/-- Child, lower bound on the multiplier when the parent is missing, parent. -/
def clvParentRow (q K r : ℕ) : Prop :=
  (q=7 ∧ K=8 ∧ r=13) ∨ (q=31 ∧ K=8 ∧ r=61) ∨
  (q=37 ∧ K=32 ∧ r=73) ∨ (q=13 ∧ K=44 ∧ r=103)

theorem clv_once {q p : ℕ} {V : Finset ℕ} (D : Data n S) (C : chrClosed n S V)
    (pm : p ∈ V) (qm : q ∈ V) : ¬ q^2 ∣ p+1 := by
  obtain ⟨qp, q2, out⟩ := mem_filter.mp (mem_of_mem_erase (C.1 qm))
  have pr := Nat.prime_of_mem_primeFactors qp
  have po := mem_of_mem_erase (C.1 pm)
  have co := (Nat.coprime_two_right.mpr (pr.odd_of_ne_two q2)).pow_left 2
  intro twice
  have dv := (arn_shifted_dvd D po twice).trans (shift D (mem_filter.mp po).1)
  exact out ((D.repeated q).mpr ⟨pr, q2, co.dvd_of_dvd_mul_left dv⟩)

theorem clv_limit {n q K r p k : ℕ} {S V : Finset ℕ} (D : Data n S) (C : chrClosed n S V)
    (row : clvParentRow q K r) (miss : r ∉ V) (pm : p ∈ V) (qm : q ∈ V)
    (eq : p+1 = q*k) (least : ∀ x ∈ V, x ∣ p+1 → q ≤ x) : K ≤ k := by
  obtain ⟨modk, five, low, mid, _⟩ := chr_multiplier D C pm qm eq least
  have ne : p ≠ r := fun e => miss (e ▸ pm)
  have pr := (ced_spec D (C.1 pm)).1
  have once := clv_once D C pm qm
  rcases row with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · omega
  · omega
  · have bad : p ≠ 295 := fun e => (by decide : ¬ Nat.Prime 295) (e ▸ pr)
    omega
  · have bad : p ≠ 25 := fun e => (by decide : ¬ Nat.Prime 25) (e ▸ pr)
    have bad' : p ≠ 415 := fun e => (by decide : ¬ Nat.Prime 415) (e ▸ pr)
    have bad'' : p ≠ 493 := fun e => (by decide : ¬ Nat.Prime 493) (e ▸ pr)
    have nk : k ≠ 26 := by
      intro h
      apply once
      rw [eq,h]
      decide
    omega

#print axioms clv_once
#print axioms clv_limit

end FiveSeedForest
