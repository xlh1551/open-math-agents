import Saxifrage53Paths

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n L : ℕ} {S O V W : Finset ℕ} {A : List ℕ} {node : Option PnxNode}

/-- Carry the previously forced primes in V. Taking 6277 consumes
73, so its child 37 can no longer be read from the free list or the
immediate children of that list. Only new primes need a free entry. -/
abbrev sxfRecord (L : ℕ) (node : Option PnxNode) (V W : Finset ℕ) : Prop :=
  qncLate L node = true ∧ phxRatio node = arnRatio W ∧ 0 < arnRatio W ∧
    ∀ q ∈ W, q < L ∧ (q ∈ V ∨ q ∈ phxFree node)

theorem sxf_exact (lim : L ≤ 22000) (ok : phxNode O A node) (known : V ⊆ O)
    (recorded : sxfRecord L node V W) : nrxPrefix O L = W := by
  obtain ⟨late,eq,pos,entries⟩ := recorded
  have free := phx_free ok
  have sub : W ⊆ nrxPrefix O L := by
    intro q qm
    obtain ⟨lt,member⟩ := entries q qm
    refine mem_filter.mpr ⟨?_,lt⟩
    rcases member with old|fresh
    · exact known old
    exact free (List.mem_toFinset.mpr fresh)
  obtain ⟨Y,inc,price⟩ := qnc_paid lim ok late
  have back := phx_unique (sub.trans inc) pos (price.symm.trans eq)
  exact Subset.antisymm (inc.trans back) sub

/-- Task 2263 takes 6277 and skips 6361, 6781 and 6793. -/
def sxfK := false::false::false::true::sgnJ
def sxfSet : Finset ℕ := insert 6277 sgnSet

theorem sxf_record : sxfRecord 7207 (phxPoint sxfK) sgnSet sxfSet := by
  decide +kernel

theorem sxf_front (start : phxLive O A [])
    (reject : ∀ path, phxLive O A path → phxPiece path ≠ true) :
    phxLive O A sxfK := by
  have live : phxLive O A phxA := by
    rcases phx_front start reject with a|b|c
    · exact a
    · exact (reject phxB b psf13_t03021).elim
    exact (reject phxC c psf13_t04004).elim
  have h := (rsm_front live reject).resolve_left (fun g => reject rsmG g psf13_t00852)
  have j := (sgn_front h reject).resolve_left (fun i => reject sgnI i psf13_t01283)
  have s32 := (phx_next j).resolve_left (fun m => reject _ m psf13_t02452)
  have s33 := (phx_next s32).resolve_right (fun m => reject _ m psf13_t02268)
  have s34 := (phx_next s33).resolve_right (fun m => reject _ m psf13_t02266)
  exact (phx_next s34).resolve_right (fun m => reject _ m psf13_t02264)

theorem sxf_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    nrxPrefix (kdnOutside n S false) 7207 = sxfSet ∧ phxPiece sxfK ≠ true := by
  obtain ⟨A,_,_,start,reject⟩ := phx_start D large shape cost
  have live := sxf_front start reject
  exact ⟨sxf_exact (L := 7207) (node := phxPoint sxfK) (A := A) (by decide)
    live (sgn_forced D large shape cost) sxf_record,reject sxfK live⟩

theorem sxf_forced (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    sxfSet ⊆ kdnOutside n S false := by
  rw [←(sxf_cases D large shape cost).1]
  exact filter_subset _ _

theorem sxf_lower (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    ∀ q ∈ kdnOutside n S false \ sxfSet, 7207 ≤ q := by
  rw [←(sxf_cases D large shape cost).1]
  exact nrx_lower _ _

/-- Exactly nineteen outside primes are below 7207, with between
nineteen and twenty-three further outside primes. -/
theorem sxf_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    let P := O \ sxfSet
    nrxPrefix O 7207 = sxfSet ∧ 6277 ∈ O ∧
      38 ≤ O.card ∧ O.card ≤ 42 ∧ 19 ≤ P.card ∧ P.card ≤ 23 ∧ phxPiece sxfK ≠ true := by
  intro O P
  have sub : sxfSet ⊆ O := sxf_forced D large shape cost
  have total : P.card + sxfSet.card = O.card := card_sdiff_add_card_eq_card sub
  have many : 38 ≤ O.card := stl_thirty_eight D large shape cost
  have cap : O.card ≤ 42 := (sgn_bounds D large shape cost).2.1
  rw [show sxfSet.card = 19 by decide] at total
  obtain ⟨eq,pending⟩ := sxf_cases D large shape cost
  exact ⟨eq,sub (by decide),many,cap,by omega,by omega,pending⟩

#print axioms sxf_exact
#print axioms sxf_record
#print axioms sxf_front
#print axioms sxf_cases
#print axioms sxf_forced
#print axioms sxf_lower
#print axioms sxf_complete

end FiveSeedForest
