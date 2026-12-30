import Amaryllis53Test

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n p : ℕ} {S : Finset ℕ}

/-- In the index-60 case, every ordinary outside prime supplied by a
repeated prime power exceeds 2^27. -/
theorem aml_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pm : p ∈ crdOutside n S \ S) (root : yrrRoot n S p) :
    2^27 < p := by
  have shape := (scl_equality D large cost).1
  have four := ((trx_complete D large cost).2 at60).1
  have sm : 17 ∈ S := by rw [shape]; decide
  by_contra! small
  have big := ywx_complete D large cost at60 pm root
  have step := (yrr_root D large shape four pm root).1
  have high : p+1 ≤ 2^27 := by omega
  have mem := aml_roots (C := 2^27) D large cost at60 (by decide) aml_checks pm root high
  obtain ⟨_,ne₁,ne₂⟩ := yyw_complete D large shape four pm root
  simp only [aml27, List.mem_cons, List.not_mem_nil, or_false] at mem
  have eq : p = 68662273 := (mem.resolve_left ne₁).resolve_left ne₂
  subst p
  have hit := (yrr_root D large shape four pm root).2.resolve_left (by decide)
  exact aml_third D large sm hit

theorem aml_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (pm : p ∈ crdOutside n S \ S) (root : yrrRoot n S p) (small : p ≤ 2^27) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 =>
    small.not_gt (aml_complete D large cost at60 pm root)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms aml_complete
#print axioms aml_raise

end FiveSeedForest
