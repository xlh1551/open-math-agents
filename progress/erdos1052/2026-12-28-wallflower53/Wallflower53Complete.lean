import Wallflower53Double

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n m lo hi : ℕ} {S W : Finset ℕ} {pool : List ℕ} {visit : WlfVisit}

def wlfRun (lo hi : ℕ) (pool : List ℕ) (visit : WlfVisit) : Bool :=
  wlfSelect (hi+1) (wlfDouble lo hi visit 48) pool 2 []

theorem wlf_expand {A B : Finset ℕ} (ready : vltReady n S W A) (sub : A ⊆ B) :
    vltReady n S W B := by
  refine ⟨ready.1, ready.2.1, ?_⟩
  intro r rm p pr ne dv
  obtain ⟨mem, rest⟩ := ready.2.2 r rm p pr ne dv
  exact ⟨mem.imp_right (fun h => sub h), rest⟩

/-- Every least vertex in the interval reaches a successful visit
with an admissible new pool, if the finite test returns true. -/
theorem wlf_complete (D : Data n S) (ready : vltReady n S W pool.toFinset)
    (mm : m ∈ W) (least : ∀ q ∈ W, m ≤ q) (low : lo ≤ m) (high : m ≤ hi)
    (test : wlfRun lo hi pool visit = true) :
    ∃ B : List ℕ, visit m B = true ∧ vltReady n S (W.erase m) (m::B).toFinset ∧
      (∀ q ∈ W.erase m, m+1 ≤ q) ∧
      (m:ℚ)/(m+1) * arnRatio (W.erase m) = arnRatio W := by
  obtain ⟨pr, rem, miss, sub, ⟨i, pos, eq⟩, step, next, price⟩ := vlt_complete D ready mm least
  let d := ∏ q ∈ vltSpent m, q
  have idn : 2*d * 2^(i-1) = m+1 := by
    calc
      _ = (2^(i-1) * 2) * d := by ring
      _ = 2^i * d := by rw [←pow_succ, Nat.sub_add_cancel pos]
      _ = m+1 := eq.symm
  have dp : 0 < 2*d := Nat.pos_of_dvd_of_pos (show 2*d ∣ m+1 from
    ⟨2^(i-1),idn.symm⟩) (Nat.succ_pos m)
  have bound := (Nat.le_of_dvd (Nat.succ_pos m) (show 2*d ∣ m+1 from
    ⟨2^(i-1),idn.symm⟩)).trans (Nat.add_le_add_right high 1)
  unfold wlfRun at test
  obtain ⟨B, kept, yes⟩ := wlf_select pool sub dp bound test
  refine ⟨B, wlf_double 48 low high idn (wlf_filter pr rem miss) yes, ?_, next, price⟩
  rw [List.toFinset_cons]
  exact wlf_expand step (insert_subset_insert m (Subset.trans subset_union_left kept))

theorem wlf_example :
    wlfRun 1701 313968 [17,43,2311,13567]
      (fun q _ => [4621,5503,73951,131071].contains q) = true ∧
    wlfRun 1701 313968 [17,43,2311,13567]
      (fun q _ => [5503,73951,131071].contains q) = false := by
  decide +kernel

#print axioms wlf_expand
#print axioms wlf_complete
#print axioms wlf_example

end FiveSeedForest
