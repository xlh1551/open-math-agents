import CarlinaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




-- Bound the ratio at x=121, or on the full interval x≥11^6.
def ctnTest (r s k h w : ℕ) : Prop :=
  let a := r*(if h=121 then 122 else 1)
  let b := s*(if h=121 then 121 else 1)
  let c := r*(h+1)
  let d := s*h
  let Q := 2^50+1
  let g := (d-c)*Q-19*d
  b ≤ a ∨ (0 < g ∧ k*d*Q < g*(max w ((b-1)/(b-a))+1))

instance (r s k h w : ℕ) : Decidable (ctnTest r s k h w) := by
  unfold ctnTest
  infer_instance

theorem ctn_table {t M m h : ℕ} (ht : t=41 ∨ t=53)
    (pair : (M,m) ∈ crlTable t) (hh : h=121 ∨ h=11^6) :
    (15 ≤ m → ctnTest (M*32*62) (2^m*31*61) (m-15) h 31) ∧
    (18 ≤ m → ctnTest (M*32*62*8) (2^m*31*61*7) (m-18) h 7) := by
  have checked : ∀ p ∈ crlTable t,
      (15 ≤ p.2 → ctnTest (p.1*32*62) (2^p.2*31*61) (p.2-15) h 31) ∧
      (18 ≤ p.2 → ctnTest (p.1*32*62*8) (2^p.2*31*61*7) (p.2-18) h 7) := by
    rcases ht with rfl|rfl <;> rcases hh with rfl|rfl <;> decide
  exact checked (M,m) pair

#print axioms ctn_table

end FiveSeedForest
