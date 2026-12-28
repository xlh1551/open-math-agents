import Rosemary53Paths

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S O T : Finset ℕ} {A : List ℕ}

/-- The remaining two prefixes of A, in reverse order. Task 852 takes
3343 and task 2565 skips it. Both select the same seventeen other primes. -/
def rsmG := [false,false,false,false,false,true,true,true,false,true,false,false,true,false,
  true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true]
def rsmH := [true,true,true,false,false,false,false,true,false,true,true,false,false,true,
  true,true,false,true,false,true,true,true,true,true,true,true]
def rsmSet : Finset ℕ :=
  {37,43,73,241,373,577,607,967,1153,1213,1291,1933,2311,3001,4027,4597,4621}

theorem rsm_records :
    qncRecord 6277 (phxPoint rsmG) (insert 3343 rsmSet) ∧
      qncRecord 4663 (phxPoint rsmH) rsmSet := by
  decide +kernel

theorem rsm_front (start : phxLive O A phxA)
    (reject : ∀ path, phxLive O A path → phxPiece path ≠ true) :
    phxLive O A rsmG ∨ phxLive O A rsmH := by
  have take {P : List Bool} (ok : phxLive O A P) (skip : phxPiece (false::P) = true) :
      phxLive O A (true::P) :=
    (phx_next ok).resolve_left (fun m => reject _ m skip)
  have skip {P : List Bool} (ok : phxLive O A P) (taken : phxPiece (true::P) = true) :
      phxLive O A (false::P) :=
    (phx_next ok).resolve_right (fun m => reject _ m taken)
  have s13 := take start psf13_t02749
  have s14 := skip s13 psf13_t02687
  have s15 := skip s14 psf13_t02685
  have s16 := take s15 psf13_t02683
  have s17 := take s16 psf13_t02681
  have s18 := skip s17 psf13_t02679
  have s19 := take s18 psf13_t02677
  have s20 := skip s19 psf13_t02659
  have s21 := skip s20 psf13_t02657
  rcases phx_next s21 with h22|g22
  · have h23 := skip h22 psf13_t02654
    have h24 := take h23 psf13_t02652
    have h25 := take h24 psf13_t02624
    exact Or.inr (take h25 psf13_t02568)
  have g23 := skip g22 psf13_t00975
  have g24 := take g23 psf13_t00973
  have g25 := take g24 psf13_t00929
  have g26 := take g25 psf13_t00873
  have g27 := skip g26 psf13_t00038
  have g28 := skip g27 psf13_t00858
  have g29 := skip g28 psf13_t00427
  have g30 := skip g29 psf13_t00855
  exact Or.inl (skip g30 psf13_t00853)

theorem rsm_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    (nrxPrefix O 6277 = insert 3343 rsmSet ∧ phxPiece rsmG ≠ true) ∨
      (nrxPrefix O 4663 = rsmSet ∧ phxPiece rsmH ≠ true) := by
  intro O
  obtain ⟨A,_,_,start,reject⟩ := phx_start D large shape cost
  have live : phxLive O A phxA := by
    rcases phx_front start reject with a|b|c
    · exact a
    · exact (reject phxB b psf13_t03021).elim
    exact (reject phxC c psf13_t04004).elim
  rcases rsm_front live reject with g|h
  · exact Or.inl ⟨qnc_exact D large shape cost (L := 6277) (node := phxPoint rsmG)
      (A := A) (by decide) g rsm_records.1,reject rsmG g⟩
  exact Or.inr ⟨qnc_exact D large shape cost (L := 4663) (node := phxPoint rsmH)
    (A := A) (by decide) h rsm_records.2,reject rsmH h⟩

theorem rsm_pending (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    phxPiece rsmG ≠ true ∨ phxPiece rsmH ≠ true := by
  rcases rsm_cases D large shape cost with g|h
  · exact Or.inl g.2
  exact Or.inr h.2

theorem rsm_forced (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    rsmSet ⊆ kdnOutside n S false := by
  rcases rsm_cases D large shape cost with g|h
  · apply Subset.trans _ (show nrxPrefix (kdnOutside n S false) 6277 ⊆ kdnOutside n S false
        from filter_subset _ _)
    rw [g.1]
    exact subset_insert _ _
  rw [←h.1]
  exact filter_subset _ _

def rsmExtra : Finset ℕ := {4663,5167,5323}

theorem rsm_rows :
    ∀ x ∈ nrxRows 5503 (nmxCatalogue false (ppvMasks false)),
      x.1 < 4663 ∨ x.1 ∈ rsmExtra := by
  decide +kernel

theorem rsm_cover (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    ∀ p ∈ O \ nrxPrefix O 4663, p < 5503 → p ∈ rsmExtra := by
  intro O p pm low
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  obtain ⟨M,hit,_,all⟩ := nrx_complete D large shape cost ha
  have masks : M = ppvMasks false := ppv_unique false (_,M) hit vector
  subst M
  have filtered := (nmx_catalogues false hit).1
  have cover := ((all 5503 (by decide)).2 _ filtered).1
  have below := nrx_lower O 4663 p pm
  obtain ⟨C,member,_⟩ := cover p (mem_filter.mpr ⟨(mem_sdiff.mp pm).1,low⟩)
  exact (rsm_rows _ member).resolve_left below.not_gt

/-- For G the price of 3343 and three factors at 6277 is at least
the price of the four smallest possibilities for H. -/
theorem rsm_price (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sub : T ⊆ kdnOutside n S false \ rsmSet) (few : T.card ≤ 4) :
    arnRatio rsmExtra * nrxPart 5503 ^ 1 ≤ arnRatio T := by
  rcases rsm_cases D large shape cost with g|h
  · have cmp : arnRatio rsmExtra * nrxPart 5503 ^ 1 ≤
        arnRatio {3343} * nrxPart 6277 ^ 3 := by decide +kernel
    apply cmp.trans
    refine rnc_price (by rw [card_singleton]; exact few) ?_ (by decide +kernel)
    intro q qm lt
    obtain ⟨inside,miss⟩ := mem_sdiff.mp (sub qm)
    have small : q ∈ nrxPrefix (kdnOutside n S false) 6277 := mem_filter.mpr ⟨inside,lt⟩
    rw [g.1] at small
    exact mem_singleton.mpr ((mem_insert.mp small).resolve_right miss)
  refine rnc_price (by rw [show rsmExtra.card = 3 by decide]; exact few) ?_ (by decide +kernel)
  intro q qm
  have rem := sub qm
  rw [←h.1] at rem
  exact rsm_cover D large shape cost q rem

theorem rsm_numbers :
    let U := nrxU false (ppvVector false)
    (U / arnRatio rsmSet).den * (2^45)^(17-12) ≤ 2^377 ∧
      U * (1+1/2^500) <
        arnRatio rsmSet * (arnRatio rsmExtra * nrxPart 5503 ^ 1 * nrxPart (2^45) ^ 13) := by
  decide +kernel

/-- At most 34 outside primes leave at most 17 beyond the common set.
Thirteen of these would be at least 2^45, so the four-factor price
already contradicts the upper end of the interval. -/
theorem rsm_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    35 ≤ (kdnOutside n S false).card := by
  let O := kdnOutside n S false
  let P := O \ rsmSet
  have sub : rsmSet ⊆ O := rsm_forced D large shape cost
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  change 35 ≤ O.card
  by_contra! few
  have total : P.card + rsmSet.card = O.card := card_sdiff_add_card_eq_card sub
  have wsize : rsmSet.card = 17 := by decide
  have count : P.card ≤ 17 := by omega
  have cap : (kdnU n S false / arnRatio rsmSet).den * (2^45)^(17-12) ≤ 2^377 := by
    rw [target]
    exact rsm_numbers.1
  have many := kdn_large D large shape ha hb sub count (Nat.two_pow_pos 45) cap
    kdn_thresholds.2.1
  obtain ⟨Z,sel,size⟩ := exists_subset_card_eq
    (show 13 ≤ (P.filter fun q => 2^45 ≤ q).card from many)
  have inc : Z ⊆ P := sel.trans (filter_subset _ _)
  have sz : (P \ Z).card + Z.card = P.card := card_sdiff_add_card_eq_card inc
  have far : nrxPart (2^45) ^ 13 ≤ arnRatio Z :=
    ecp_coarse size.le (fun q qm => (mem_filter.mp (sel qm)).2)
  have mid : arnRatio rsmExtra * nrxPart 5503 ^ 1 ≤ arnRatio (P \ Z) :=
    rsm_price D large shape cost sdiff_subset (by omega)
  have split : arnRatio (P \ Z) * arnRatio Z = arnRatio P := prod_sdiff inc
  have bound := (kdn_interval D large ha hb sub).2
  rw [target] at bound
  apply rsm_numbers.2.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _
    (show 0 ≤ arnRatio rsmSet from prod_nonneg fun _ _ => by positivity)
  exact (mul_le_mul mid far (pow_nonneg (ner_part _) _)
    (prod_nonneg fun _ _ => by positivity)).trans split.le

/-- The only mask disjoint from the seventeen forced outside primes. -/
def rsmMask : Finset ℕ :=
  {7,31,67,127,151,157,211,271,631,1087,1801,2887,3391,8191}

theorem rsm_unique :
    ∀ A ∈ ppvMasks false, Disjoint A.toFinset rsmSet → A.toFinset = rsmMask := by
  decide +kernel

theorem rsm_selected (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    rsmMask ⊆ lotChosen n S := by
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  obtain ⟨G,E,ok,eq,sep⟩ := mlw_complete D large shape cost ha
  obtain ⟨M,hit,A,pick,sub⟩ := mnx_classify ok
  have masks : M = ppvMasks false := ppv_unique false (_,M) hit vector
  subst M
  have away : Disjoint A.toFinset rsmSet := disjoint_left.mpr fun _ am qm =>
    disjoint_left.mp sep (sub am) (rsm_forced D large shape cost qm)
  rw [←rsm_unique A pick away, ←eq]
  exact sub

theorem rsm_powers :
    (∀ s ∈ crlLabels 53, s ^ fmtGet (ppvVector false) s ∣ ∏ q ∈ rsmMask, (q+1)) ∧
      (∀ q ∈ lotKeys, q ∈ rsmMask ∨ ∃ s ∈ crlLabels 53, s ∣ q+1) := by
  decide +kernel

/-- The forced shifts exhaust the charge at every odd support prime.
In particular no other shift in the forest rooted at two can use one. -/
theorem rsm_source (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    ∀ q ∈ sourceForest n S 2 \ rsmMask, ∀ s ∈ S, ¬s ∣ q+1 := by
  intro q qm s sm dv
  have inc : rsmMask ⊆ sourceForest n S 2 := by
    intro p pm
    exact mem_of_mem_erase (lot_inside n S (rsm_selected D large shape cost pm))
  have prime := ((D.repeated s).mp sm).1
  have label : s ∈ crlLabels 53 := shape ▸ sm
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have spent : charge (sourceForest n S 2) s ≤ charge rsmMask s := by
    rw [←fmt_get (sourceForest n S 2) label, vector]
    exact (prime.pow_dvd_iff_le_factorization
      (show (∏ p ∈ rsmMask, (p+1)) ≠ 0 from (prod_pos fun p _ => Nat.succ_pos p).ne')).mp
        (rsm_powers.1 s label)
  have split : charge (sourceForest n S 2 \ rsmMask) s + charge rsmMask s =
      charge (sourceForest n S 2) s := by
    rw [ffw_charge, ffw_charge, ffw_charge, sum_sdiff inc]
  have extra : 0 < charge (sourceForest n S 2 \ rsmMask) s :=
    prime.factorization_pos_of_dvd
      (show (∏ p ∈ sourceForest n S 2 \ rsmMask, (p+1)) ≠ 0 from
        (prod_pos fun p _ => Nat.succ_pos p).ne')
      (dv.trans (dvd_prod_of_mem (fun p : ℕ => p+1) qm))
  exact (Nat.lt_add_of_pos_left extra).not_ge (split.le.trans spent)

/-- The selection among the forty terminal keys is exact. All four
free keys are selected and no additional paid key can occur. -/
theorem rsm_mask (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    lotChosen n S = rsmMask := by
  apply Subset.antisymm _ (rsm_selected D large shape cost)
  intro q qm
  rcases rsm_powers.2 q (mem_inter.mp qm).2 with yes|⟨s,sm,dv⟩
  · exact yes
  by_contra miss
  have src : q ∈ sourceForest n S 2 := mem_of_mem_erase (lot_inside n S qm)
  exact rsm_source D large shape cost q (mem_sdiff.mpr ⟨src,miss⟩) s (shape.symm ▸ sm) dv

theorem rsm_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    35 ≤ O.card ∧ rsmSet ⊆ O ∧ lotChosen n S = rsmMask ∧
      (phxPiece rsmG ≠ true ∨ phxPiece rsmH ≠ true) :=
  ⟨rsm_count D large shape cost,rsm_forced D large shape cost,
    rsm_mask D large shape cost,rsm_pending D large shape cost⟩

#print axioms rsm_records
#print axioms rsm_front
#print axioms rsm_cases
#print axioms rsm_pending
#print axioms rsm_forced
#print axioms rsm_rows
#print axioms rsm_cover
#print axioms rsm_price
#print axioms rsm_numbers
#print axioms rsm_count
#print axioms rsm_unique
#print axioms rsm_selected
#print axioms rsm_powers
#print axioms rsm_source
#print axioms rsm_mask
#print axioms rsm_complete

end FiveSeedForest
