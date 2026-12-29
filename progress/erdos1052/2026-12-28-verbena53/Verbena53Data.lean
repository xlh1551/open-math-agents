import Valeriana53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def vrbAllowed (b : Bool) : List ValState :=
  if b then [
    ({17}, {43, 2311, 13567}),
    ({17}, {7, 31, 43, 157, 8191}),
    ({17}, {127, 271, 1087, 2311, 8191}),
    ({17}, {7, 31, 1087, 2311, 3391, 13567}),
    ({17}, {7, 37, 43, 67, 211, 607, 8191}),
    ({17}, {7, 31, 157, 211, 271, 2311, 3391, 13567}),
    ({17}, {31, 43, 67, 157, 211, 2311, 8191, 13567}),
    ({17}, {157, 271, 607, 1087, 2311, 3391, 8191, 13567}),
    ({17}, {7, 43, 67, 127, 157, 607, 2311, 3391, 13567}),
    ({17}, {31, 37, 43, 211, 271, 1087, 2311, 8191, 13567}),
    ({17}, {31, 67, 127, 157, 211, 271, 1087, 2311, 8191}),
    ({17}, {7, 37, 43, 127, 271, 607, 1087, 2311, 3391, 13567}),
    ({17}, {7, 31, 37, 43, 67, 127, 157, 211, 271, 607, 1087, 2311, 3391, 8191, 13567})]
  else [
    ({17}, {7, 31, 43, 157, 8191}),
    ({17}, {7, 37, 43, 67, 211, 607, 8191}),
    ({17}, {31, 67, 127, 157, 211, 271, 1087, 2311, 8191}),
    ({53}, {31, 37, 67, 607, 1087, 2311}),
    ({53}, {31, 37, 67, 157, 211, 271, 607, 2311}),
    ({53}, {31, 37, 43, 157, 211, 271, 607, 1087, 3391, 8191}),
    ({17, 53}, {7, 31, 1087, 2311, 3391}),
    ({17, 53}, {7, 31, 157, 211, 271, 2311, 3391}),
    ({17, 53}, {31, 43, 67, 157, 211, 2311, 8191}),
    ({17, 53}, {7, 43, 67, 127, 157, 607, 2311, 3391}),
    ({17, 53}, {7, 31, 37, 43, 67, 127, 157, 211, 271, 607, 1087, 2311, 3391, 8191})]

def vrb13567 : VacRow := (13567, 13566999, 256000)

def vrbRows (b : Bool) : List VacRow :=
  if b then vrb13567 :: vac31 :: vac37 :: vacRows else vac31 :: vac37 :: vacRows

def vrbReject (b : Bool) (a d : ℕ) : Bool :=
  decide (1000011*d*2^Nat.log2 (1000000*a / (valLo b*d)) < 1000000*a)

def vrbScan (b : Bool) (Z : Finset ℕ) (rows : List VacRow) :
    ℕ → ℕ → Finset ℕ → Bool :=
  rows.foldr
    (fun r f a d Y => f a d Y && f (a*r.2.1) (d*r.2.2) (insert r.1 Y))
    (fun a d Y => vrbReject b a d || decide ((Z,Y) ∈ vrbAllowed b))

theorem vrb_rows (b : Bool) : tulKeys b ⊆ ((vrbRows b).map Prod.fst).toFinset ∧
    ∀ r ∈ vrbRows b, 0 < r.2.2 ∧ vacCoeff r.1 = (r.2.1 : ℚ) / r.2.2 := by
  cases b <;> decide +kernel

theorem vrb_base : valBase {17} = 120000/2353 ∧ valBase {53} = 159000000/1000003 ∧
    valBase {17,53} = 6360000000000/2353007059 := by
  decide +kernel

#print axioms vrb_rows
#print axioms vrb_base

end FiveSeedForest
