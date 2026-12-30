import Yew53Block07

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem ywx_rows (j : ℕ) (lo : 1 ≤ j) (hi : j < 5462) : ywxAccept (3072*j+1) := by
  by_cases h0 : j < 684
  · exact ywx_block00 j (by omega) h0
  by_cases h1 : j < 1367
  · exact ywx_block01 j (by omega) h1
  by_cases h2 : j < 2050
  · exact ywx_block02 j (by omega) h2
  by_cases h3 : j < 2733
  · exact ywx_block03 j (by omega) h3
  by_cases h4 : j < 3416
  · exact ywx_block04 j (by omega) h4
  by_cases h5 : j < 4099
  · exact ywx_block05 j (by omega) h5
  by_cases h6 : j < 4782
  · exact ywx_block06 j (by omega) h6
  exact ywx_block07 j (by omega) hi

variable {n q : ℕ} {S : Finset ℕ}

/-- Only two small members of the progression are compatible
with the certified outside shifts. Neither can be a root. -/
theorem ywx_pair (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ crdOutside n S \ S) (stride : 3072 ∣ q-1) (low : q ≤ 2^24) :
    q = 623617 ∨ q = 10383361 := by
  obtain ⟨m, out⟩ := mem_sdiff.mp qm
  have pos := (crl_plain D m out).2.1.one_lt
  obtain ⟨j, eq⟩ := stride
  have res := ywx_rows j (by omega) (by omega)
  rw [show 3072*j+1 = q by omega] at res
  rcases res with a | b | ⟨L, ok⟩
  · exact Or.inl a
  · exact Or.inr b
  exact (ywx_path D (ywx_small D large cost at60) qm L ok).elim

theorem ywx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ crdOutside n S \ S) (hit : yrrRoot n S q) : 2^24 < q := by
  have shape := (scl_equality D large cost).1
  have four := ((trx_complete D large cost).2 at60).1
  obtain ⟨stride, first, second⟩ := yyw_complete D large shape four qm hit
  by_contra! low
  exact (ywx_pair D large cost at60 qm stride low).elim first second

theorem ywx_parent (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ crdOutside n S \ S) (low : q ≤ 2^24) :
    ∃ p ∈ crdOutside n S \ S, q < p ∧ q ∣ p+1 :=
  (yrr_parent D qm).resolve_left (fun hit =>
    low.not_gt (ywx_complete D large cost at60 qm hit))

#print axioms ywx_rows
#print axioms ywx_pair
#print axioms ywx_complete
#print axioms ywx_parent

end FiveSeedForest
