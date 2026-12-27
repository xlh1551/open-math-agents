import CarnationComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s q m a v : ℕ} {S : Finset ℕ}

-- The Lucas certificates for the level-six obstruction are adapted from
-- the first four private lemmas of FiveNoFiveNewLevels.

theorem cne_prime523 : Nat.Prime 523 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,1),(3,2),(29,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

theorem cne_prime156901 : Nat.Prime 156901 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=18) (fs:=[(2,2),(3,1),(5,2),(523,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cne_prime523

theorem cne_prime46146251 : Nat.Prime 46146251 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=26) (fs:=[(2,1),(5,4),(19,1),(29,1),(67,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

theorem cne_prime316955440822738177 : Nat.Prime 316955440822738177 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=59) (fs:=[(2,8),(3,2),(19,1),(156901,1),(46146251,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cne_prime156901
  · exact cne_prime46146251

#print axioms cne_prime523
#print axioms cne_prime156901
#print axioms cne_prime46146251
#print axioms cne_prime316955440822738177

end FiveSeedForest
