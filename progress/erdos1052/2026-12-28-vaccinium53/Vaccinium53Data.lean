import Urtica53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

abbrev VacRow := ℕ × ℕ × ℕ

def vacReject (a b : ℕ) : Bool :=
  decide (1000011 * b * 2^Nat.log2 (1000000*a / (999919*b)) < 1000000*a)

def vacScan (rows : List VacRow) : ℕ → ℕ → Bool :=
  rows.foldr (fun r f a b => f a b && f (a*r.2.1) (b*r.2.2)) vacReject

def vacCoeff (q : ℕ) : ℚ := (aubOdd (crlLabels 53) {q} : ℚ) * llbY q

def vacRows : List VacRow := [(7, 6429679, 8000000), (43, 42992179, 4000000), (67, 33484359, 2000000), (127, 126998797, 128000000), (157, 78214293, 1000000), (211, 105247069, 2000000), (271, 270437437, 16000000), (607, 1212999, 64000), (1087, 1086999, 64000), (2311, 1155059509, 4000000), (3391, 3390474609, 64000000), (8191, 16380999, 16384000)]
def vac31 : VacRow := (31, 30435531, 32000000)
def vac37 : VacRow := (37, 36496089, 2000000)

theorem vac_rows : ∀ r ∈ vac31 :: vac37 :: vacRows,
    0 < r.2.2 ∧ vacCoeff r.1 = (r.2.1 : ℚ) / r.2.2 := by
  decide +kernel

theorem vac_base :
    (3:ℚ) * 17 / llpRate 17 = 120000/2353 ∧
    (3:ℚ) * 53 / llpRate 53 = 159000000/1000003 := by
  decide +kernel

#print axioms vac_rows
#print axioms vac_base

end FiveSeedForest
