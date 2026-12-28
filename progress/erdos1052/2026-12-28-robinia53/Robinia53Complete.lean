import Robinia53Paths

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ}

/-- The live path at task 3817 and the corresponding outside primes. -/
def rbnF := [false,false,true,false,false] ++ qncE
def rbnSetF : Finset ℕ := insert 5323 qncSetE
def rbnExtra : Finset ℕ := {6277,6361,6781}

theorem rbn_record : qncRecord 6277 (phxPoint rbnF) rbnSetF := by
  decide +kernel

theorem rbn_rows :
    ∀ x ∈ nrxRows 6793 (nmxCatalogue false (ppvMasks false)),
      x.1 < 6277 ∨ x.1 ∈ rbnExtra := by
  decide +kernel

/-- Three catalogue rows occur from 6277 through 6792. -/
theorem rbn_cover (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    ∀ p ∈ O \ nrxPrefix O 6277, p < 6793 → p ∈ rbnExtra := by
  intro O p pm low
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  obtain ⟨M,hit,_,all⟩ := nrx_complete D large shape cost ha
  have masks : M = ppvMasks false := ppv_unique false (_,M) hit vector
  subst M
  have filtered := (nmx_catalogues false hit).1
  have cover := ((all 6793 (by decide)).2 _ filtered).1
  have below := nrx_lower O 6277 p pm
  obtain ⟨C,member,_⟩ := cover p (mem_filter.mpr ⟨(mem_sdiff.mp pm).1,low⟩)
  exact (rbn_rows _ member).resolve_left below.not_gt

theorem rbn_numbers :
    let U := nrxU false (ppvVector false)
    (U / arnRatio rbnSetF).den * (2^39)^(17-12) ≤ 2^377 ∧
      U * (1+1/2^500) <
        arnRatio rbnSetF * (arnRatio rbnExtra * nrxPart 6793 ^ 1 * nrxPart (2^39) ^ 13) := by
  decide +kernel

/-- At most 36 outside primes would leave at most 17 after prefix F.
The reduced denominator then forces thirteen of them above or at 2^39,
leaving at most four other factors in the ratio. -/
theorem rbn_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (row : nrxPrefix (kdnOutside n S false) 6277 = rbnSetF) :
    37 ≤ (kdnOutside n S false).card := by
  let O := kdnOutside n S false
  let W := nrxPrefix O 6277
  let P := O \ W
  have sub : W ⊆ O := filter_subset _ _
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  change W = rbnSetF at row
  change 37 ≤ O.card
  by_contra! few
  have total : P.card + W.card = O.card := card_sdiff_add_card_eq_card sub
  have wsize : W.card = 19 := by rw [row]; decide
  have count : P.card ≤ 17 := by omega
  have cap : (kdnU n S false / arnRatio W).den * (2^39)^(17-12) ≤ 2^377 := by
    rw [target, row]
    exact rbn_numbers.1
  have many := kdn_large D large shape ha hb sub count (Nat.two_pow_pos 39) cap
    kdn_thresholds.2.1
  obtain ⟨Z,sel,size⟩ := exists_subset_card_eq
    (show 13 ≤ (P.filter fun q => 2^39 ≤ q).card from many)
  have inc : Z ⊆ P := sel.trans (filter_subset _ _)
  have sz : (P \ Z).card + Z.card = P.card := card_sdiff_add_card_eq_card inc
  have far : nrxPart (2^39) ^ 13 ≤ arnRatio Z :=
    ecp_coarse size.le (fun q qm => (mem_filter.mp (sel qm)).2)
  have mid : arnRatio rbnExtra * nrxPart 6793 ^ 1 ≤ arnRatio (P \ Z) :=
    rnc_price (by rw [show rbnExtra.card = 3 by decide]; omega)
      (fun q qm => rbn_cover D large shape cost q (mem_sdiff.mp qm).1)
      (by decide +kernel)
  have split : arnRatio (P \ Z) * arnRatio Z = arnRatio P := prod_sdiff inc
  have bound := (kdn_interval D large ha hb sub).2
  rw [target] at bound
  have strict := rbn_numbers.2
  rw [←row] at strict
  apply strict.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ arnRatio W from prod_nonneg fun _ _ => by positivity)
  exact (mul_le_mul mid far (pow_nonneg (ner_part _) _)
    (prod_nonneg fun _ _ => by positivity)).trans split.le

variable {O : Finset ℕ} {A : List ℕ}

/-- The only surviving continuation of E skips 4663 and 5167,
takes 5323, and skips 5503 and 5623. -/
theorem rbn_front (start : phxLive O A qncE)
    (reject : ∀ path, phxLive O A path → phxPiece path ≠ true) :
    phxLive O A rbnF := by
  have take {P : List Bool} (ok : phxLive O A P) (skip : phxPiece (false::P) = true) :
      phxLive O A (true::P) :=
    (phx_next ok).resolve_left (fun m => reject _ m skip)
  have skip {P : List Bool} (ok : phxLive O A P) (taken : phxPiece (true::P) = true) :
      phxLive O A (false::P) :=
    (phx_next ok).resolve_right (fun m => reject _ m taken)
  have s27 := skip start psf13_t03475
  have s28 := skip s27 psf13_t03516
  have s29 := take s28 psf13_t03874
  have s30 := skip s29 psf13_t03820
  exact skip s30 psf13_t03818

theorem rbn_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    (nrxPrefix O 1214 = phxSetA ∧ 32 ≤ O.card ∧ phxPiece phxA ≠ true) ∨
      (nrxPrefix O 6277 = rbnSetF ∧ 37 ≤ O.card ∧ phxPiece rbnF ≠ true) := by
  intro O
  obtain ⟨A,_,_,start,reject⟩ := phx_start D large shape cost
  rcases phx_front start reject with a|b|c
  · exact Or.inl ⟨phx_exact D large shape cost (node := phxPoint phxA) (A := A)
        a phx_records.1,(ptx_complete D large shape cost).1,reject phxA a⟩
  · exact (reject phxB b psf13_t03021).elim
  rcases qnc_front c reject with d|e
  · exact (reject qncD d psf13_t03237).elim
  have f := rbn_front e reject
  have row := qnc_exact D large shape cost (L := 6277) (node := phxPoint rbnF)
    (A := A) (by decide) f rbn_record
  exact Or.inr ⟨row,rbn_count D large shape cost row,reject rbnF f⟩

theorem rbn_pending (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    phxPiece phxA ≠ true ∨ phxPiece rbnF ≠ true := by
  rcases rbn_cases D large shape cost with a|f
  · exact Or.inl a.2.2
  exact Or.inr f.2.2

/-- If 631 is outside, 5323 must also occur and at least thirty-seven
outside primes are needed. -/
theorem rbn_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    631 ∈ O → nrxPrefix O 6277 = rbnSetF ∧ 37 ≤ O.card ∧
      4663 ∉ O ∧ 5167 ∉ O ∧ 5323 ∈ O ∧ 5503 ∉ O ∧ 5623 ∉ O ∧ phxPiece rbnF ≠ true := by
  intro O known
  rcases rbn_cases D large shape cost with a|f
  · have small : 631 ∈ nrxPrefix O 1214 := mem_filter.mpr ⟨known,by decide⟩
    rw [a.1] at small
    exact ((by decide : 631 ∉ phxSetA) small).elim
  have inside (p : ℕ) (lt : p < 6277) : p ∈ O ↔ p ∈ rbnSetF := by
    rw [←f.1]
    simp [O,nrxPrefix,lt]
  refine ⟨f.1,f.2.1,?_,?_,?_,?_,?_,f.2.2⟩
  · rw [inside 4663 (by decide)]
    decide
  · rw [inside 5167 (by decide)]
    decide
  · rw [inside 5323 (by decide)]
    decide
  · rw [inside 5503 (by decide)]
    decide
  · rw [inside 5623 (by decide)]
    decide

#print axioms rbn_record
#print axioms rbn_rows
#print axioms rbn_cover
#print axioms rbn_numbers
#print axioms rbn_count
#print axioms rbn_front
#print axioms rbn_cases
#print axioms rbn_pending
#print axioms rbn_complete

end FiveSeedForest
