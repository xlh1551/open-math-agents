import ElecampaneComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

/-- The first flag selects support 41 and the second selects exponent
two at 11. The latter can now occur only on support 53. -/
def eldA (i a : Bool) : Finset ℕ :=
  if a then {17,19,53,79} else crlLabels (if i then 41 else 53)

def eldList (i a : Bool) : List ℕ :=
  if a then [7,31,37,43,67,127,151,157,211,271,373,577,607,631,1087,1291,1801,2311,2887,3001,3391,4027,5167,7207,8191,10111,11551,12007,13567,16111,16747,21487,24547]
  else if i then [7,31,37,43,67,127,151,157,163,241,271,373,577,607,631,967,1087,1291,2311,2887,3001,3343,3361,3607,4597,5167,5323,8191,10111,11551,12007,13903,14431,17137,19843,21487,22303,24547]
  else [7,31,37,43,67,127,151,157,211,241,271,373,577,607,631,967,1087,1291,1801,2311,2887,3001,3343,3391,4027,4597,4663,5167,5323,7207,8191,10111,11551,12007,13567,13903,16111,16747,21487,22153,24547]

def eldZ (i a : Bool) : Finset ℕ := (eldList i a).toFinset

def eldR (i a : Bool) : ℚ :=
  if a then 257/1000000 else if i then 373/1000000 else 3534/10000000

/-- A proper divisor is needed only for a shift that could otherwise
come from an unlisted terminal in the forest. -/
def eldRow (i a : Bool) (B : ℕ) (x : ℕ × ℕ) : Bool :=
  let y := x.1
  let d := x.2
  decide (0 < y ∧ 2 ∣ y ∧ y ∣ B ∧
    (y % 6 = 2 → 2 < y → y-1 ∉ eldZ i a → 1 < d ∧ d < y-1 ∧ d ∣ y-1))

def eldExcluded (i a : Bool) (y : ℕ) :=
  0 < y ∧ 2 ∣ y ∧ y.primeFactors ⊆ insert 2 (eldA i a) ∧
    (y % 6 = 2 → 2 < y → y-1 ∉ eldZ i a → ¬ (y-1).Prime)

/-- Check divisibility, strict order and the integer numerator before
transferring the computation to the rational sum. -/
theorem eld_ledger {i a : Bool} (L : List (ℕ × ℕ)) (B M : ℕ) (hb : 0 < B)
    (supp : B.primeFactors ⊆ insert 2 (eldA i a))
    (rows : L.all (eldRow i a B) = true)
    (asc : (L.map Prod.fst).IsChain (· < ·))
    (total : ((L.map Prod.fst).map (fun y => B/y)).sum = M) :
    ∃ E : Finset ℕ, (∀ y ∈ E, eldExcluded i a y) ∧
      (∑ y ∈ E, (1:ℚ)/y) = (M:ℚ)/B := by
  let E := (L.map Prod.fst).toFinset
  have ok (y : ℕ) (hy : y ∈ E) : y ∣ B ∧ eldExcluded i a y := by
    obtain ⟨⟨x,d⟩, hm, hx⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    change x = y at hx
    subst x
    have hr := List.all_eq_true.mp rows (y,d) hm
    simp only [eldRow, decide_eq_true_eq] at hr
    obtain ⟨yp, ye, dv, bad⟩ := hr
    refine ⟨dv, yp, ye, (Nat.primeFactors_mono dv hb.ne').trans supp, ?_⟩
    intro modp big miss pp
    obtain ⟨lo, hi, f⟩ := bad modp big miss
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

#print axioms eld_ledger

end FiveSeedForest
