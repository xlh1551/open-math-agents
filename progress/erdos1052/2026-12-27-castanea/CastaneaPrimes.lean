import CaspiaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




-- Adapt the Lucas certificates from FiveNoFiveNewLevels and FiveNoFivePrimes2.
theorem cst_prime1289 : Nat.Prime 1289 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=11) (fs:=[(2,3),(7,1),(23,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

theorem cst_prime10313 : Nat.Prime 10313 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=14) (fs:=[(2,3),(1289,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cst_prime1289

theorem cst_prime1087 : Nat.Prime 1087 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,1),(3,1),(181,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

theorem cst_prime4349 : Nat.Prime 4349 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,2),(1087,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cst_prime1087

theorem cst_prime8699 : Nat.Prime 8699 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=14) (fs:=[(2,1),(4349,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cst_prime4349

theorem cst_prime30707471 : Nat.Prime 30707471 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=25) (fs:=[(2,1),(5,1),(353,1),(8699,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cst_prime8699

theorem cst_prime61414943 : Nat.Prime 61414943 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=26) (fs:=[(2,1),(30707471,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cst_prime30707471

theorem cst_prime234850742033 : Nat.Prime 234850742033 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=38) (fs:=[(2,4),(239,1),(61414943,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cst_prime61414943

theorem cst_prime15939757728663263586608161 : Nat.Prime 15939757728663263586608161 := by
  apply FermatIndexClosure.prime_certificate (a:=26) (fuel:=84) (fs:=[(2,5),(3,1),(5,1),(7,1),(17,1),(29,2),(137,1),(10313,1),(234850742033,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cst_prime10313
  · exact cst_prime234850742033

theorem cst_prime31879515457326527173216321 : Nat.Prime 31879515457326527173216321 := by
  apply FermatIndexClosure.prime_certificate (a:=26) (fuel:=85) (fs:=[(2,6),(3,1),(5,1),(7,1),(17,1),(29,2),(137,1),(10313,1),(234850742033,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cst_prime10313
  · exact cst_prime234850742033

theorem cst_prime232073 : Nat.Prime 232073 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=18) (fs:=[(2,3),(29009,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num : Nat.Prime 29009)

theorem cst_prime31129845205681 : Nat.Prime 31129845205681 := by
  apply FermatIndexClosure.prime_certificate (a:=19) (fuel:=45) (fs:=[(2,4),(3,3),(5,1),(13,1),(17,1),(281,1),(232073,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cst_prime232073

#print axioms cst_prime1289
#print axioms cst_prime10313
#print axioms cst_prime1087
#print axioms cst_prime4349
#print axioms cst_prime8699
#print axioms cst_prime30707471
#print axioms cst_prime61414943
#print axioms cst_prime234850742033
#print axioms cst_prime15939757728663263586608161
#print axioms cst_prime31879515457326527173216321
#print axioms cst_prime232073
#print axioms cst_prime31129845205681

end FiveSeedForest
