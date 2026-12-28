import Salvia53Root

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n c h k t : ℕ} {S T : Finset ℕ}

/-- The subtree ending at 976 includes 852. Thus only H survives. -/
theorem svx_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    nrxPrefix O 4663 = rsmSet ∧ 37 ≤ O.card ∧ phxPiece rsmH ≠ true := by
  intro O
  rcases rsm_cases D large shape cost with g|h
  · exact (g.2 psf13_t00852).elim
  exact ⟨h.1,rsv_complete D large shape cost,h.2⟩

theorem svx_pending (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    phxPiece rsmH ≠ true := (svx_cases D large shape cost).2.2

theorem svx_paid : 28 ≤ ∑ p ∈ rsmSet, branchCost p := by
  have eq : charge rsmSet 2 = ∑ q ∈ rsmSet, branchCost q := by
    rw [ffw_charge]
    simp only [Nat.factorization_def _ Nat.prime_two, branchCost]
  rw [←eq]
  have dv : 2^28 ∣ ∏ p ∈ rsmSet, (p+1) := by decide +kernel
  exact (Nat.prime_two.pow_dvd_iff_le_factorization
    (show (∏ p ∈ rsmSet, (p+1)) ≠ 0 from (prod_pos fun p _ => Nat.succ_pos p).ne')).mp dv

/-- Every residual subset spends at most six bits beyond one per prime.
The sharper allowance drops by one for every outside prime above 37. -/
theorem svx_budget (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sel : T ⊆ kdnOutside n S false \ rsmSet) :
    let O := kdnOutside n S false
    O.card + (∑ q ∈ T, branchCost q) ≤ 43 + T.card ∧
      (∑ q ∈ T, branchCost q) ≤ 6 + T.card := by
  intro O
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have bits := (mlw_index D shape).2.1
  rw [vector, show fmtBits (ppvVector false) = 59 by decide +kernel] at bits
  have sub : rsmSet ∪ T ⊆ O :=
    union_subset (rsm_forced D large shape cost) (sel.trans sdiff_subset)
  have dis : Disjoint rsmSet T :=
    disjoint_left.mpr fun _ m qm => (mem_sdiff.mp (sel qm)).2 m
  have budget := kdn_budget D hb sub
  have total : (O \ (rsmSet ∪ T)).card + (rsmSet ∪ T).card = O.card :=
    card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint dis, show rsmSet.card = 17 by decide] at total
  change (∑ p ∈ rsmSet ∪ T, branchCost p) + 0 +
    (5 + (O \ (rsmSet ∪ T)).card) ≤ kdnM n S at budget
  rw [sum_union dis] at budget
  have spent := svx_paid
  have many : 37 ≤ O.card := (svx_cases D large shape cost).2.1
  omega

theorem svx_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    let P := O \ rsmSet
    O.card ≤ 43 ∧ 20 ≤ P.card ∧ P.card ≤ 26 := by
  intro O P
  have prior : 37 ≤ O.card := (svx_cases D large shape cost).2.1
  have total : P.card + rsmSet.card = O.card :=
    card_sdiff_add_card_eq_card (rsm_forced D large shape cost)
  have wsize : rsmSet.card = 17 := by decide
  have cap : O.card ≤ 43 := by
    simpa using (svx_budget D large shape cost (empty_subset _)).1
  omega

theorem svx_numbers :
    let U := nrxU false (ppvVector false)
    let d := (U / arnRatio rsmSet).den
    d * (2^40)^(26-11) ≤ 2^759 ∧
    U * (1+1/2^500) < arnRatio rsmSet *
      (nrxPart 50000 ^ 11 * (arnRatio rsmExtra * nrxPart 5503 ^ 0) * nrxPart (2^40) ^ 12) ∧
    nrxPart (2^32) ^ 13 ≤ nrxPart 6610000000 ^ 20 ∧
    U * (1+1/2^500) < arnRatio rsmSet * (rsvHigh * nrxPart (2^73) ^ 20) ∧
    d * (6610000000 * 6610000000^6) ≤ 2^377 ∧
    d * (2^73 * (2^74 * 58000^5)) ≤ 2^377 ∧
    d * 50000^4 ≤ 2^212 := by
  decide +kernel

/-- After setting aside twelve very large primes there are at most
fourteen others. Just three below 50000 would leave the ratio too high. -/
theorem svx_small (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    4 ≤ ((kdnOutside n S false \ rsmSet).filter fun p => p < 50000).card := by
  let O := kdnOutside n S false
  let P := O \ rsmSet
  have row : nrxPrefix O 4663 = rsmSet := (svx_cases D large shape cost).1
  have sub : rsmSet ⊆ O := rsm_forced D large shape cost
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  have count : 20 ≤ P.card ∧ P.card ≤ 26 := (svx_count D large shape cost).2
  have cap : (kdnU n S false / arnRatio rsmSet).den * (2^40)^(26-11) ≤ 2^759 := by
    rw [target]
    exact svx_numbers.1
  have many := kdn_large D large shape ha hb sub count.2 (Nat.two_pow_pos 40) cap
    kdn_thresholds.1
  obtain ⟨Z,sel,size⟩ := exists_subset_card_eq
    (show 12 ≤ (P.filter fun q => 2^40 ≤ q).card from many)
  have inc : Z ⊆ P := sel.trans (filter_subset _ _)
  have sz : (P \ Z).card + Z.card = P.card := card_sdiff_add_card_eq_card inc
  have far : nrxPart (2^40) ^ 12 ≤ arnRatio Z :=
    ecp_coarse size.le (fun q qm => (mem_filter.mp (sel qm)).2)
  by_contra! few
  have few' : ((P \ Z).filter fun p => p < 50000).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (Nat.le_of_lt_succ few)
  obtain ⟨X,tiny,inside,num⟩ := exists_subsuperset_card_eq
    (filter_subset (fun q => q < 50000) (P \ Z)) few' (by omega : 3 ≤ (P \ Z).card)
  have total := card_sdiff_add_card_eq_card inside
  have cheap : arnRatio rsmExtra * nrxPart 5503 ^ 0 ≤ arnRatio X := by
    refine rnc_price (by rw [show rsmExtra.card = 3 by decide]; exact num.le) ?_
      (by decide +kernel)
    intro q qm
    have rem : q ∈ O \ rsmSet := (mem_sdiff.mp (inside qm)).1
    rw [←row] at rem
    exact rsm_cover D large shape cost q rem
  have mid : nrxPart 50000 ^ 11 ≤ arnRatio ((P \ Z) \ X) := by
    apply ecp_coarse (by omega)
    intro q qm
    obtain ⟨member,miss⟩ := mem_sdiff.mp qm
    exact le_of_not_gt fun lt => miss (tiny (mem_filter.mpr ⟨member,lt⟩))
  have split : arnRatio (P \ Z) * arnRatio Z = arnRatio P := prod_sdiff inc
  have parts : arnRatio ((P \ Z) \ X) * arnRatio X = arnRatio (P \ Z) :=
    prod_sdiff inside
  have first : nrxPart 50000 ^ 11 * (arnRatio rsmExtra * nrxPart 5503 ^ 0) ≤
      arnRatio (P \ Z) :=
    (mul_le_mul mid cheap (mul_nonneg
      (show 0 ≤ arnRatio rsmExtra from prod_nonneg fun _ _ => by positivity)
      (pow_nonneg (ner_part _) _)) (prod_nonneg fun _ _ => by positivity)).trans parts.le
  have bound := (kdn_interval D large ha hb sub).2
  rw [target] at bound
  apply svx_numbers.2.1.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _
    (show 0 ≤ arnRatio rsmSet from prod_nonneg fun _ _ => by positivity)
  exact (mul_le_mul first far (pow_nonneg (ner_part _) _)
    (prod_nonneg fun _ _ => by positivity)).trans split.le

/-- Even with up to twenty further primes, the seventh cannot be at
least 2^73. Otherwise the six least would satisfy the forbidden interval
from Rue. The product bound also uses the five below 58000 when the
seventh is large enough for that comparison. -/
theorem svx_seven (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let P := kdnOutside n S false \ rsmSet
    let d := (nrxU false (ppvVector false) / arnRatio rsmSet).den
    ∃ Y ⊆ P.filter (fun q => q < 2^73), Y.card = 7 ∧ d * (∏ q ∈ Y, q) ≤ 2^377 := by
  intro P d
  let O := kdnOutside n S false
  have sub : rsmSet ⊆ O := rsm_forced D large shape cost
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  have count : 20 ≤ P.card ∧ P.card ≤ 26 := (svx_count D large shape cost).2
  obtain ⟨T,inc,six,order⟩ := rsv_first (show 6 ≤ P.card by omega)
  let Z := P \ T
  have sz : Z.card + T.card = P.card := card_sdiff_add_card_eq_card inc
  have rest : Z.card ≤ 20 := by omega
  have ne : Z.Nonempty := card_pos.mp (by omega)
  let p := Z.min' ne
  have pm : p ∈ P \ T := min'_mem Z ne
  obtain ⟨inside,miss⟩ := mem_sdiff.mp pm
  have floor : ∀ q ∈ Z, p ≤ q := fun q qm => min'_le _ _ qm
  have finish (lt : p < 2^73) (cap : d * (p * ∏ q ∈ T, q) ≤ 2^377) :
      ∃ Y ⊆ P.filter (fun q => q < 2^73), Y.card = 7 ∧ d * (∏ q ∈ Y, q) ≤ 2^377 := by
    refine ⟨insert p T,insert_subset (mem_filter.mpr ⟨inside,lt⟩) ?_,?_,?_⟩
    · exact fun q qm => mem_filter.mpr ⟨inc qm,(order p pm _ qm).trans_lt lt⟩
    · rw [card_insert_of_notMem miss,six]
    · rw [prod_insert miss]
      exact cap
  by_cases low : p < 6610000000
  · have cheap : (∏ q ∈ T, q) ≤ 6610000000^6 := by
      calc
        _ ≤ ∏ _q ∈ T, 6610000000 :=
          prod_le_prod' fun q qm => (order p pm q qm).trans low.le
        _ = 6610000000^6 := by rw [prod_const,six]
    exact finish (low.trans (by decide)) ((Nat.mul_le_mul_left d
      (Nat.mul_le_mul low.le cheap)).trans svx_numbers.2.2.2.2.1)
  have split : arnRatio T * arnRatio Z = arnRatio P := by
    rw [mul_comm]
    exact prod_sdiff inc
  have bound := (kdn_interval D large ha hb sub).2
  change arnRatio rsmSet * arnRatio P ≤ _ at bound
  rw [target, ←split] at bound
  have far : nrxPart (2^32) ^ 13 ≤ arnRatio Z :=
    svx_numbers.2.2.1.trans (ecp_coarse rest fun q qm => (le_of_not_gt low).trans (floor q qm))
  have tail := rsv_small D large shape cost inc six far bound
  have top : p < 2^73 := by
    by_contra! big
    have farther : nrxPart (2^73) ^ 20 ≤ arnRatio Z :=
      ecp_coarse rest fun q qm => big.trans (floor q qm)
    have lo : rsvLow < arnRatio P := by
      have all : arnRatio P * arnRatio rsmSet = arnRatio O := prod_sdiff sub
      have lt := (kdn_interval D large ha hb (show O ⊆ kdnOutside n S false from Subset.rfl)).1
      rw [target] at lt
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ arnRatio rsmSet from
        prod_nonneg fun _ _ => by positivity)
      rw [all,rsv_numbers.2.2.2.1]
      exact lt
    have nn : 0 ≤ arnRatio T := prod_nonneg fun _ _ => by positivity
    have below := lo.trans_le (split.ge.trans (mul_le_of_le_one_right nn (arn_upper Z)))
    apply rsv_gap D large shape cost inc six tail below
    by_contra! bad
    apply svx_numbers.2.2.2.1.not_ge
    apply le_trans _ bound
    apply mul_le_mul_of_nonneg_left _
      (show 0 ≤ arnRatio rsmSet from prod_nonneg fun _ _ => by positivity)
    exact mul_le_mul bad.le farther (pow_nonneg (ner_part _) _) nn
  have cheap := rsv_product six tail (fun q qm => (order p pm q qm).trans
    (top.le.trans (by decide : 2^73 ≤ 2^74)))
  exact finish top ((Nat.mul_le_mul_left d (Nat.mul_le_mul top.le cheap)).trans
    svx_numbers.2.2.2.2.2.1)

/-- After absorbing a known product, absorb enough further primes
below 2^t to leave at most k. The denominator estimate forbids this. -/
theorem svx_move (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sub : T ⊆ kdnOutside n S false \ rsmSet) (size : T.card = c)
    (cap : (nrxU false (ppvVector false) / arnRatio rsmSet).den * (∏ q ∈ T, q) ≤ 2^h)
    (fit : kdnFits (h + t * (26-c-k)) k) :
    k < ((kdnOutside n S false \ rsmSet).filter fun q => 2^t ≤ q).card := by
  let P := kdnOutside n S false \ rsmSet
  let Q := P \ T
  let Z := Q.filter fun q => 2^t ≤ q
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  have forced := rsm_forced D large shape cost
  have core : {17,19,53,79} ⊆ cynH S false := by rw [shape]; decide
  obtain ⟨A,eq⟩ := kdn_cancel D large ha hb forced
  have count : P.card ≤ 26 := (svx_count D large shape cost).2.2
  have sz : Q.card + T.card = P.card := card_sdiff_add_card_eq_card sub
  have total : (Q \ Z).card + Z.card = Q.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  by_contra! few
  have left : Z.card ≤ k :=
    (card_le_card (filter_subset_filter _ (show Q ⊆ P from sdiff_subset))).trans few
  obtain ⟨W,sel,num⟩ := exists_subset_card_eq (show Q.card - k ≤ (Q \ Z).card by omega)
  have inc : W ⊆ Q := sel.trans sdiff_subset
  have dis : Disjoint T W := disjoint_left.mpr fun _ m wm => (mem_sdiff.mp (inc wm)).2 m
  have pick : T ∪ W ⊆ P := union_subset sub (inc.trans sdiff_subset)
  have cheap : (∏ q ∈ W, q) ≤ (2^t)^(26-c-k) := by
    calc
      _ ≤ ∏ _q ∈ W, 2^t := by
        apply prod_le_prod'
        intro q qm
        obtain ⟨member,miss⟩ := mem_sdiff.mp (sel qm)
        exact le_of_not_gt fun lt => miss (mem_filter.mpr ⟨member,lt.le⟩)
      _ = (2^t)^W.card := prod_const _
      _ ≤ (2^t)^(26-c-k) := Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
  have room : (kdnU n S false / arnRatio rsmSet).den * (∏ q ∈ T ∪ W, q) ≤
      2^(h + t * (26-c-k)) := by
    rw [target,prod_union dis,←mul_assoc,pow_add,pow_mul]
    exact Nat.mul_le_mul cap cheap
  have many := kdn_move D large shape (cyn_sub S false) core
    (sdiff_subset.trans sdiff_subset) (Rat.den_pos _) eq pick room fit
  have last : (P \ (T ∪ W)).card + (T ∪ W).card = P.card :=
    card_sdiff_add_card_eq_card pick
  rw [card_union_of_disjoint dis] at last
  change k < (P \ (T ∪ W)).card at many
  omega

/-- A pair (k,t) asserts that at least k+1 remaining primes are ≥ 2^t. -/
def svxRanks : List (ℕ × ℕ) :=
  [(0,82304),(1,43427),(2,22979),(3,12196),(4,6491),(5,3464),(6,1850),
   (7,986),(8,520),(9,267),(10,127),(11,49),(12,16)]

theorem svx_fits :
    ∀ v ∈ svxRanks, kdnFits (377 + v.2 * (26-7-v.1)) v.1 ∨
      kdnFits (212 + v.2 * (26-4-v.1)) v.1 := by
  unfold kdnFits
  decide +kernel

theorem svx_ranks (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let P := kdnOutside n S false \ rsmSet
    ∀ v ∈ svxRanks, v.1 < (P.filter fun q => 2^v.2 ≤ q).card := by
  intro P v vm
  rcases svx_fits v vm with seven|four
  · obtain ⟨T,sel,size,cap⟩ := svx_seven D large shape cost
    exact svx_move D large shape cost (sel.trans (filter_subset _ _)) size cap seven
  obtain ⟨T,sel,size⟩ := exists_subset_card_eq (svx_small D large shape cost)
  have cheap : (∏ q ∈ T, q) ≤ 50000^4 := by
    calc
      _ ≤ ∏ _q ∈ T, 50000 := prod_le_prod' fun q qm => (mem_filter.mp (sel qm)).2.le
      _ = 50000^4 := by rw [prod_const,size]
  have cap : (nrxU false (ppvVector false) / arnRatio rsmSet).den * (∏ q ∈ T, q) ≤ 2^212 :=
    (Nat.mul_le_mul_left _ cheap).trans svx_numbers.2.2.2.2.2.2
  exact svx_move D large shape cost (sel.trans (filter_subset _ _)) size cap four

set_option exponentiation.threshold 82304 in
/-- Exact prefix H, the outside count, and selected size constraints
on the primes beyond that prefix. -/
theorem svx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    let P := O \ rsmSet
    nrxPrefix O 4663 = rsmSet ∧ 37 ≤ O.card ∧ O.card ≤ 43 ∧
      4 ≤ (P.filter fun q => q < 50000).card ∧
      7 ≤ (P.filter fun q => q < 2^73).card ∧
      12 ≤ (P.filter fun q => 2^49 ≤ q).card ∧
      ∃ q ∈ P, 2^82304 ≤ q := by
  intro O P
  obtain ⟨row,many,_⟩ := svx_cases D large shape cost
  obtain ⟨T,sel,size,_⟩ := svx_seven D large shape cost
  have ranks := svx_ranks D large shape cost
  have top : 0 < (P.filter fun q => 2^82304 ≤ q).card := ranks (0,82304) (by decide)
  obtain ⟨p,pm⟩ := card_pos.mp top
  exact ⟨row,many,(svx_count D large shape cost).1,svx_small D large shape cost,
    size.ge.trans (card_le_card sel),ranks (11,49) (by decide),p,mem_filter.mp pm⟩

#print axioms svx_cases
#print axioms svx_pending
#print axioms svx_paid
#print axioms svx_budget
#print axioms svx_count
#print axioms svx_numbers
#print axioms svx_small
#print axioms svx_seven
#print axioms svx_move
#print axioms svx_fits
#print axioms svx_ranks
#print axioms svx_complete

end FiveSeedForest
