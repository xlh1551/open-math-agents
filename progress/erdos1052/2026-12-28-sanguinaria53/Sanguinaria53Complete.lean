import Sanguinaria53Paths

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n c : ℕ} {S O T : Finset ℕ} {A : List ℕ}

/-- The two surviving paths take or skip 4663, respectively. Both
skip 5167, take 5323 and skip 5503 and 5623. -/
def sgnI := false::false::true::false::true::rsmH
def sgnJ := false::false::true::false::false::rsmH
def sgnSet : Finset ℕ := insert 5323 rsmSet

theorem sgn_records :
    qncRecord 6277 (phxPoint sgnI) (insert 4663 sgnSet) ∧
      qncRecord 6277 (phxPoint sgnJ) sgnSet := by
  decide +kernel

theorem sgn_front (start : phxLive O A rsmH)
    (reject : ∀ path, phxLive O A path → phxPiece path ≠ true) :
    phxLive O A sgnI ∨ phxLive O A sgnJ := by
  have take {P : List Bool} (ok : phxLive O A P) (skip : phxPiece (false::P) = true) :
      phxLive O A (true::P) :=
    (phx_next ok).resolve_left (fun m => reject _ m skip)
  have skip {P : List Bool} (ok : phxLive O A P) (taken : phxPiece (true::P) = true) :
      phxLive O A (false::P) :=
    (phx_next ok).resolve_right (fun m => reject _ m taken)
  rcases phx_next start with j27|i27
  · have j28 := skip j27 psf13_t01623
    have j29 := take j28 psf13_t02562
    have j30 := skip j29 psf13_t02456
    exact Or.inr (skip j30 psf13_t02454)
  have i28 := skip i27 psf13_t00985
  have i29 := take i28 psf13_t01518
  have i30 := skip i29 psf13_t01286
  exact Or.inl (skip i30 psf13_t01284)

theorem sgn_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    (nrxPrefix O 6277 = insert 4663 sgnSet ∧ phxPiece sgnI ≠ true) ∨
      (nrxPrefix O 6277 = sgnSet ∧ phxPiece sgnJ ≠ true) := by
  intro O
  obtain ⟨A,_,_,start,reject⟩ := phx_start D large shape cost
  have live : phxLive O A phxA := by
    rcases phx_front start reject with a|b|c
    · exact a
    · exact (reject phxB b psf13_t03021).elim
    exact (reject phxC c psf13_t04004).elim
  have h := (rsm_front live reject).resolve_left (fun g => reject rsmG g psf13_t00852)
  rcases sgn_front h reject with i|j
  · exact Or.inl ⟨qnc_exact D large shape cost (L := 6277) (node := phxPoint sgnI)
      (A := A) (by decide) i sgn_records.1,reject sgnI i⟩
  exact Or.inr ⟨qnc_exact D large shape cost (L := 6277) (node := phxPoint sgnJ)
    (A := A) (by decide) j sgn_records.2,reject sgnJ j⟩

theorem sgn_pending (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    phxPiece sgnI ≠ true ∨ phxPiece sgnJ ≠ true := by
  rcases sgn_cases D large shape cost with i|j
  · exact Or.inl i.2
  exact Or.inr j.2

theorem sgn_forced (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    sgnSet ⊆ kdnOutside n S false := by
  apply Subset.trans _ (show nrxPrefix (kdnOutside n S false) 6277 ⊆ kdnOutside n S false
    from filter_subset _ _)
  rcases sgn_cases D large shape cost with i|j
  · rw [i.1]
    exact subset_insert _ _
  exact j.1.ge

/-- Charge a fixed set of additional primes by a single divisibility test. -/
theorem sgn_charge (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sel : T ⊆ kdnOutside n S false \ rsmSet)
    (dv : 2^c ∣ ∏ p ∈ T, (p+1)) :
    (kdnOutside n S false).card + c ≤ 43 + T.card := by
  have eq : charge T 2 = ∑ q ∈ T, branchCost q := by
    rw [ffw_charge]
    simp only [Nat.factorization_def _ Nat.prime_two, branchCost]
  have paid : c ≤ charge T 2 := (Nat.prime_two.pow_dvd_iff_le_factorization
    (show (∏ p ∈ T, (p+1)) ≠ 0 from (prod_pos fun p _ => Nat.succ_pos p).ne')).mp dv
  rw [eq] at paid
  exact (Nat.add_le_add_left paid _).trans (svx_budget D large shape cost sel).1

theorem sgn_bounds (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    5323 ∈ O ∧ O.card ≤ 42 ∧ (4663 ∈ O → O.card ≤ 40) := by
  intro O
  have hit : 5323 ∈ O := sgn_forced D large shape cost (by decide : 5323 ∈ sgnSet)
  have one : ({5323} : Finset ℕ) ⊆ O \ rsmSet :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hit,by decide⟩)
  have first : O.card + 2 ≤ 43 + ({5323} : Finset ℕ).card :=
    sgn_charge D large shape cost one (by decide +kernel)
  rw [card_singleton] at first
  refine ⟨hit,by omega,?_⟩
  intro extra
  have two : ({4663,5323} : Finset ℕ) ⊆ O \ rsmSet :=
    insert_subset (mem_sdiff.mpr ⟨extra,by decide⟩) one
  have second : O.card + 5 ≤ 43 + ({4663,5323} : Finset ℕ).card :=
    sgn_charge D large shape cost two (by decide +kernel)
  rw [show ({4663,5323} : Finset ℕ).card = 2 by decide] at second
  omega

/-- The exact prefixes below 6277 and the two remaining count windows. -/
theorem sgn_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    let P := O \ nrxPrefix O 6277
    5323 ∈ O ∧ 37 ≤ O.card ∧ O.card ≤ 42 ∧
      ((nrxPrefix O 6277 = insert 4663 sgnSet ∧ 4663 ∈ O ∧ O.card ≤ 40 ∧
        18 ≤ P.card ∧ P.card ≤ 21 ∧ phxPiece sgnI ≠ true) ∨
       (nrxPrefix O 6277 = sgnSet ∧ 4663 ∉ O ∧
        19 ≤ P.card ∧ P.card ≤ 24 ∧ phxPiece sgnJ ≠ true)) := by
  intro O P
  have prior : 37 ≤ O.card := (svx_cases D large shape cost).2.1
  have limits : 5323 ∈ O ∧ O.card ≤ 42 ∧ (4663 ∈ O → O.card ≤ 40) :=
    sgn_bounds D large shape cost
  have sub : nrxPrefix O 6277 ⊆ O := filter_subset _ _
  have total : P.card + (nrxPrefix O 6277).card = O.card := card_sdiff_add_card_eq_card sub
  refine ⟨limits.1,prior,limits.2.1,?_⟩
  rcases sgn_cases D large shape cost with i|j
  · have row : nrxPrefix O 6277 = insert 4663 sgnSet := i.1
    have hit : 4663 ∈ O := sub (by rw [row]; exact mem_insert_self _ _)
    have cap := limits.2.2 hit
    rw [row,show (insert 4663 sgnSet).card = 19 by decide] at total
    exact Or.inl ⟨row,hit,cap,by omega,by omega,i.2⟩
  have row : nrxPrefix O 6277 = sgnSet := j.1
  have miss : 4663 ∉ O := by
    intro m
    have early : 4663 ∈ nrxPrefix O 6277 := mem_filter.mpr ⟨m,by decide⟩
    rw [row] at early
    exact (by decide : 4663 ∉ sgnSet) early
  have cap := limits.2.1
  rw [row,show sgnSet.card = 18 by decide] at total
  exact Or.inr ⟨row,miss,by omega,by omega,j.2⟩

#print axioms sgn_records
#print axioms sgn_front
#print axioms sgn_cases
#print axioms sgn_pending
#print axioms sgn_forced
#print axioms sgn_charge
#print axioms sgn_bounds
#print axioms sgn_complete

end FiveSeedForest
