import Viscaria53Shift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

/-- Available primes and the numerator and denominator of the
normalized product of the already removed vertices. -/
abbrev VsaRow := List ℕ × ℕ × ℕ

def vsaRows : List VsaRow := [
  ([7, 17, 31, 43, 157, 8191], 611976779547, 549755813888),
  ([31, 53, 127, 157, 271, 1087, 2311, 3391], 75625369050996470729, 73786976294838206464),
  ([7, 37, 43, 53, 607, 3391], 1214956055957, 1099511627776),
  ([31, 37, 53, 67, 607, 1087, 2311], 18631744737813609, 18014398509481984),
  ([7, 17, 43, 127, 1087, 3391, 8191], 19620650315250173, 18014398509481984),
  ([7, 17, 67, 127, 2311], 2340051581, 2147483648),
  ([37, 43, 67, 127, 157, 211, 271, 607, 8191], 604262605384751044051, 590295810358705651712),
  ([37, 43, 67, 127, 607, 1087, 8191], 73165082122533061, 72057594037927936),
  ([7, 37, 127, 271, 607, 1087, 3391], 19944300123802957, 18014398509481984),
  ([31, 37, 211, 271, 1087, 8191], 583958029057519, 562949953421312),
  ([17, 43, 2311, 13567], 68757868041, 68719476736),
  ([17, 127, 271, 1087, 2311, 8191], 36116828207807829, 36028797018963968),
  ([31, 127, 157, 271, 1087, 2311, 3391, 13567], 19358667583299417327931, 18889465931478580854784),
  ([7, 31, 37, 43, 67, 127, 211], 619856118553, 549755813888),
  ([7, 67, 127, 157, 607, 3391], 19248314096767, 17592186044416),
  ([7, 37, 43, 607, 3391, 13567], 311005826625823, 281474976710656),
  ([31, 67, 157, 211, 8191], 563579944789, 549755813888)]

def vsaP (r : VsaRow) : ℚ := (r.2.1:ℚ)/r.2.2

def vsaMatch (r : VsaRow) (X Z : Finset ℕ) (t : ℚ) : Prop :=
  r.1.toFinset = X ∪ Z ∧ vsaP r * t = arnRatio X

theorem vsa_rows : ∀ r ∈ vsaRows, 0 < r.2.1 ∧ 0 < r.2.2 ∧ r.1.Nodup := by
  decide +kernel

/-- For each proper state at least one side has a listed normalized
product. The choice of side may depend on the state. -/
theorem vsa_table (b : Bool) :
    ∀ x ∈ vrbAllowed b, vrbRank b x < vrbHeight b →
      vsaFits x ∧ ∃ r ∈ vsaRows, vsaMatch r x.2 x.1 (vsaT x) ∨
        vsaMatch r (tulKeys b \ x.2) (valBudget b \ x.1) (fmtRatio tmxH50.1 / vsaT x) := by
  unfold vsaFits vsaMatch
  cases b <;> decide +kernel

#print axioms vsa_rows
#print axioms vsa_table

end FiveSeedForest
