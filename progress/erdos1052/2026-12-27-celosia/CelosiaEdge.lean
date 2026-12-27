import CastorComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {q r : ℕ}

-- Use integer eighths for the finite part of the edge check.
def cedShort : List ℕ := [13,43,61,67,73,127,313]
def cedNext : List ℕ := [7,31,37,157]

def cedScale (q : ℕ) : ℕ :=
  if q ∈ cedShort then 2 else if q ∈ cedNext then 5 else 8

def cedC (q : ℕ) : ℚ := (cedScale q : ℚ)/8

theorem ced_bounds (q : ℕ) : 2 ≤ cedScale q ∧ cedScale q ≤ 8 := by
  unfold cedScale
  split_ifs <;> decide

theorem ced_unit (q : ℕ) : 0 ≤ cedC q ∧ cedC q ≤ 1 := by
  have hi : (cedScale q : ℚ) ≤ 8 := by exact_mod_cast (ced_bounds q).2
  unfold cedC
  exact ⟨by positivity, by linarith⟩

-- No prime can be a parent at multiplier two for the first list.
-- For the second list such a parent always belongs to the first.
theorem ced_double (rp : r.Prime) (eq : r+1 = q*2) :
    8 + cedScale r ≤ 2*cedScale q := by
  have bad : ∀ s ∈ cedShort, ¬ (2*s-1).Prime := by decide
  have below : ∀ s ∈ cedNext, cedScale (2*s-1) = 2 := by decide
  have same : r = 2*q-1 := by omega
  have first : q ∉ cedShort := fun h => bad _ h (same ▸ rp)
  by_cases hit : q ∈ cedNext
  · have two := below _ hit
    rw [←same] at two
    simpa only [two, show cedScale q = 5 by simp [cedScale, first, hit]] using
      (by decide : (8:ℕ)+2 ≤ 2*5)
  rw [show cedScale q = 8 by simp [cedScale, first, hit]]
  have := (ced_bounds r).2
  omega

theorem ced_edge (rp : r.Prime) (rm : r%6 = 1) (qm : q%6 = 1) (dv : q ∣ r+1) :
    (q:ℚ)*(1+cedC r) ≤ (r+1)*cedC q := by
  obtain ⟨k, eq⟩ := dv
  have res : k%6 = 2 := by
    have h := congrArg (fun z : ℕ => z%6) eq
    rw [Nat.add_mod, rm, Nat.mul_mod, qm, one_mul, Nat.mod_mod] at h
    exact h.symm
  have step : 8+cedScale r ≤ k*cedScale q := by
    by_cases two : k = 2
    · subst k
      exact ced_double rp eq
    have lo : 8 ≤ k := by omega
    exact (show 8+cedScale r ≤ 8*2 by have := (ced_bounds r).2; omega).trans
      (Nat.mul_le_mul lo (ced_bounds q).1)
  have scaled : q*(8+cedScale r) ≤ (r+1)*cedScale q := by
    rw [eq, mul_assoc]
    exact Nat.mul_le_mul_left q step
  have cast : (q:ℚ)*(8+cedScale r) ≤ (r+1)*cedScale q := by exact_mod_cast scaled
  unfold cedC
  linarith only [cast]

#print axioms ced_bounds
#print axioms ced_unit
#print axioms ced_double
#print axioms ced_edge

end FiveSeedForest
