import ArnicaComplete

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p q r : ℕ} {S T : Finset ℕ}

def ascPool (S : Finset ℕ) (p : ℕ) :=
  (Icc 7 (arnU p)).filter fun r => r.Prime ∧ r%3=1 ∧ r∉S

def ascPay (S T : Finset ℕ) := ∏ s∈insert 2 S,s^charge T s

-- This test uses only p, one of the two supports and a finite set of
-- vertices. Its decision procedure does not require a bound on n.
def AscTest (S : Finset ℕ) (p : ℕ) (T : Finset ℕ) : Prop :=
  Shape S ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧
  1<arnU p ∧ ¬(arnU p).Prime ∧ Squarefree (arnU p) ∧
  (∀ s∈insert 2 S,¬s∣arnU p) ∧
  arnU p*shiftProduct T=ascPay S T*(∏ r∈T,r) ∧
  (∀ r∈T,r∣arnU p → 2*p<r) ∧
  (∃ r∈T,r∣arnU p ∧ r%8=3 ∧ ∃ z∈S,z%3=2 ∧ z∣r+1)

instance ascDecidable (S : Finset ℕ) (p : ℕ) (T : Finset ℕ) :
    Decidable (AscTest S p T) := by
  unfold AscTest Shape
  infer_instance

def ascCandidates (S : Finset ℕ) (p : ℕ) :=
  (ascPool S p).powerset.filter (AscTest S p)

theorem asc_mem : T∈ascCandidates S p ↔ T⊆ascPool S p ∧ AscTest S p T := by
  rw [ascCandidates,mem_filter,mem_powerset]

theorem asc_pool : r∈ascPool S p ↔ (7≤r ∧ r≤arnU p) ∧ r.Prime ∧ r%3=1 ∧ r∉S := by
  rw [ascPool,mem_filter,mem_Icc]

theorem asc_base (shape : Shape S) (m : r∈insert 2 S) : r.Prime := by
  rcases shape with h|h <;> rw [h] at m <;> simp only [mem_insert,mem_singleton] at m
  all_goals rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem asc_step (qp : q.Prime) (q2 : q≠2) (rp : r.Prime) (r2 : r≠2) (dv : r∣q+1) :
    r<q := by
  have hit := (Nat.coprime_two_left.mpr (rp.odd_of_ne_two r2)).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (qp.odd_of_ne_two q2).add_one) dv
  have := Nat.le_of_dvd (Nat.succ_pos q) hit
  have := rp.two_le
  omega

#print axioms asc_mem
#print axioms asc_pool
#print axioms asc_base
#print axioms asc_step

end FiveSeedForest
