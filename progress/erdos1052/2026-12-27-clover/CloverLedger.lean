import CloverHarmonic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

/-- A witness for an excluded shift. Only large shifts with residue two
modulo six require a proper divisor of the predecessor. -/
def clvRow (B : ℕ) (a : ℕ × ℕ) : Bool :=
  let y := a.1
  let d := a.2
  decide (0 < y ∧ 2 ∣ y ∧ y ∣ B ∧
    (8192 < y → y % 6 = 2 → 1 < d ∧ d < y-1 ∧ d ∣ y-1))

def clvExcluded (S : Finset ℕ) (y : ℕ) :=
  0 < y ∧ 2 ∣ y ∧ y.primeFactors ⊆ insert 2 S ∧
    (8192 < y → y % 6 = 2 → ¬ (y-1).Prime)

/-- Check divisibility, strict order and the integer numerator before
transferring the computation to the rational sum. -/
theorem clv_ledger (L : List (ℕ × ℕ)) (B M : ℕ) (hb : 0 < B)
    (supp : B.primeFactors ⊆ insert 2 S)
    (rows : L.all (clvRow B) = true)
    (asc : (L.map Prod.fst).IsChain (· < ·))
    (total : ((L.map Prod.fst).map (fun y => B/y)).sum = M) :
    ∃ E : Finset ℕ, (∀ y ∈ E, clvExcluded S y) ∧
      (∑ y ∈ E, (1:ℚ)/y) = (M:ℚ)/B := by
  let E := (L.map Prod.fst).toFinset
  have ok (y : ℕ) (hy : y ∈ E) : y ∣ B ∧ clvExcluded S y := by
    obtain ⟨⟨x,d⟩, hm, hx⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    change x = y at hx
    subst x
    have hr := List.all_eq_true.mp rows (y,d) hm
    simp only [clvRow, decide_eq_true_eq] at hr
    obtain ⟨yp, ye, dv, bad⟩ := hr
    refine ⟨dv, yp, ye, (Nat.primeFactors_mono dv hb.ne').trans supp, ?_⟩
    intro big modp pp
    obtain ⟨lo, hi, f⟩ := bad big modp
    rcases pp.eq_one_or_self_of_dvd d f with e|e
    · exact lo.ne' e
    exact hi.ne e
  refine ⟨E, fun y hy => (ok y hy).2, ?_⟩
  have num : (∑ y ∈ E, B/y) = M := by
    rw [List.sum_toFinset _ asc.pairwise.nodup]
    exact total
  apply (eq_div_iff (by positivity : (B:ℚ) ≠ 0)).mpr
  rw [sum_mul, ← num, Nat.cast_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [Nat.cast_div_charZero (ok y hy).1, div_mul_eq_mul_div, one_mul]

#print axioms clv_ledger

end FiveSeedForest
