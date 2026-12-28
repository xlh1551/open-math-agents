import Santolina53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n p : ℕ} {S T Z : Finset ℕ}

def stlRows := rsvTail.erase 6361
def stlExtra : Finset ℕ := {6277,6781,6793}

theorem stl_rows :
    ∀ a ∈ nrxRows 58000 (nmxCatalogue false (ppvMasks false)),
      a.1 < 6277 ∨ a.1 = 6361 ∨ a.1 ∈ stlRows := by
  decide +kernel

/-- The extra factor 5323 is already inside the prefix. Begin Rue's
six-factor scan at its ratio rather than at one. -/
theorem stl_scan : stlRows.Pairwise (· ≤ ·) ∧ (∀ p ∈ stlRows, p ≤ 58000) ∧
    (∀ p ∈ stlRows, p < 7207 → p ∈ stlExtra) ∧
    rsvScan stlRows 6 5323 5324 = true := by
  decide +kernel

/-- The only row we need to remove is 6361. Its shift requires
the ordinary child 3181, absent from the exact prefix. -/
theorem stl_cover (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    ∀ q ∈ kdnOutside n S false \ sgnSet, q < 58000 → q ∈ stlRows := by
  intro q qm lt
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  obtain ⟨M,hit,_,all⟩ := nrx_complete D large shape cost ha
  have masks : M = ppvMasks false := ppv_unique false (_,M) hit vector
  subst M
  have filtered := (nmx_catalogues false hit).1
  have cover := ((all 58000 (by decide)).2 _ filtered).1
  have inside := (mem_sdiff.mp qm).1
  obtain ⟨C,member,_⟩ := cover q (mem_filter.mpr ⟨inside,lt⟩)
  rcases (stl_rows _ member).resolve_left (stl_lower D large shape cost q qm).not_gt with eq|ok
  · have bad : q = 6361 := eq
    subst q
    have child := (lvd_child D ha hb inside (q := 3181) (by decide +kernel)
      (by decide) (by rw [shape]; decide) (by decide)).1
    have early : 3181 ∈ nrxPrefix (kdnOutside n S false) 6277 :=
      mem_filter.mpr ⟨child,by decide⟩
    rw [(stl_cases D large shape cost).1] at early
    exact ((by decide : 3181 ∉ sgnSet) early).elim
  exact ok

theorem stl_price (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sub : T ⊆ kdnOutside n S false \ sgnSet) (few : T.card ≤ 4) :
    arnRatio stlExtra * nrxPart 7207 ^ 1 ≤ arnRatio T := by
  refine rnc_price (by rw [show stlExtra.card = 3 by decide]; exact few) ?_ (by decide +kernel)
  intro q qm lt
  exact stl_scan.2.2.1 q (stl_cover D large shape cost q (sub qm)
    (lt.trans (by decide))) lt

theorem stl_gap (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sub : T ⊆ kdnOutside n S false \ sgnSet) (six : T.card = 6)
    (tail : (T.filter fun q => 58000 ≤ q).card ≤ 1)
    (low : rsvLow / nrxPart 5323 < arnRatio T)
    (high : arnRatio T ≤ rsvHigh / nrxPart 5323) : False := by
  have pos : 0 < nrxPart 5323 := by decide +kernel
  have lo := (div_lt_iff₀ pos).mp low
  have hi := (le_div_iff₀ pos).mp high
  rw [mul_comm (arnRatio T)] at lo hi
  obtain ⟨order,cap,_,ok⟩ := stl_scan
  exact Bool.false_ne_true ((rsv_scan order cap
    (fun q qm => stl_cover D large shape cost q (sub qm)) tail six (by decide)
    (nmx_part 5323) lo hi).symm.trans ok)

theorem stl_numbers :
    let U := nrxU false (ppvVector false)
    let d := (U / arnRatio sgnSet).den
    d * (2^31 * (2^31)^6) ≤ 2^377 ∧
    d * (2^72 * (58000^2 * 2^72 * 15000^3)) ≤ 2^377 ∧
    U * (1+1/2^500) < arnRatio sgnSet *
      (arnRatio stlExtra * nrxPart 7207 ^ 1 * nrxPart 58000 ^ 2 * nrxPart (2^31) ^ 13) ∧
    U * (1+1/2^500) < arnRatio sgnSet *
      (nrxPart 15000 ^ 4 * nrxPart 6277 ^ 2 * nrxPart (2^31) ^ 13) ∧
    (rsvLow / nrxPart 5323) * arnRatio sgnSet = U ∧
    U * (1+1/2^500) < arnRatio sgnSet * (rsvHigh / nrxPart 5323 * nrxPart (2^72) ^ 13) := by
  decide +kernel

/-- Moving a seventh factor along with the least six must exceed
the limit for twelve remaining factors. -/
theorem stl_move (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (count : (kdnOutside n S false \ sgnSet).card = 19)
    (sub : T ⊆ kdnOutside n S false \ sgnSet) (six : T.card = 6)
    (mem : p ∈ (kdnOutside n S false \ sgnSet) \ T)
    (cap : (nrxU false (ppvVector false) / arnRatio sgnSet).den *
      (p * ∏ q ∈ T, q) ≤ 2^377) : False := by
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  have forced := sgn_forced D large shape cost
  have core : {17,19,53,79} ⊆ cynH S false := by rw [shape]; decide
  obtain ⟨A,eq⟩ := kdn_cancel D large ha hb forced
  obtain ⟨inside,miss⟩ := mem_sdiff.mp mem
  have inc : insert p T ⊆ kdnOutside n S false \ sgnSet := insert_subset inside sub
  have room : (kdnU n S false / arnRatio sgnSet).den * (∏ q ∈ insert p T, q) ≤ 2^377 := by
    rw [target,prod_insert miss]
    exact cap
  have many := kdn_move D large shape (cyn_sub S false) core
    (sdiff_subset.trans sdiff_subset) (Rat.den_pos _) eq inc room kdn_thresholds.2.1
  have total := card_sdiff_add_card_eq_card inc
  rw [card_insert_of_notMem miss, six, count] at total
  change 12 < ((kdnOutside n S false \ sgnSet) \ insert p T).card at many
  omega

/-- If two of the six least factors reach 58000 then the four-factor
comparison from stl_price already contradicts the upper bound. -/
theorem stl_small (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sub : T ⊆ kdnOutside n S false \ sgnSet) (six : T.card = 6)
    (far : nrxPart (2^31) ^ 13 ≤ arnRatio Z)
    (bound : arnRatio sgnSet * (arnRatio T * arnRatio Z) ≤
      nrxU false (ppvVector false) * (1+1/2^500)) :
    (T.filter fun q => 58000 ≤ q).card ≤ 1 := by
  by_contra! many
  obtain ⟨X,sel,size⟩ := exists_subset_card_eq
    (show 2 ≤ (T.filter fun q => 58000 ≤ q).card from many)
  have inc := sel.trans (filter_subset _ _)
  have total := card_sdiff_add_card_eq_card inc
  have cheap := stl_price D large shape cost (T := T \ X)
    (sdiff_subset.trans sub) (by omega)
  have mid : nrxPart 58000 ^ 2 ≤ arnRatio X :=
    ecp_coarse size.le fun q qm => (mem_filter.mp (sel qm)).2
  have split : arnRatio (T \ X) * arnRatio X = arnRatio T := prod_sdiff inc
  have first : arnRatio stlExtra * nrxPart 7207 ^ 1 * nrxPart 58000 ^ 2 ≤ arnRatio T :=
    (mul_le_mul cheap mid (pow_nonneg (ner_part _) _)
      (prod_nonneg fun _ _ => by positivity)).trans split.le
  apply stl_numbers.2.2.1.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _
    (show 0 ≤ arnRatio sgnSet from prod_nonneg fun _ _ => by positivity)
  exact mul_le_mul first far (pow_nonneg (ner_part _) _) (prod_nonneg fun _ _ => by positivity)

/-- At least three of the six least factors must be below 15000.
Otherwise even two at 6277 would leave the ratio too high. -/
theorem stl_tiny (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sub : T ⊆ kdnOutside n S false \ sgnSet) (six : T.card = 6)
    (far : nrxPart (2^31) ^ 13 ≤ arnRatio Z)
    (bound : arnRatio sgnSet * (arnRatio T * arnRatio Z) ≤
      nrxU false (ppvVector false) * (1+1/2^500)) :
    3 ≤ (T.filter fun q => q < 15000).card := by
  by_contra! few
  obtain ⟨X,sel,inc,size⟩ := exists_subsuperset_card_eq
    (filter_subset (fun q => q < 15000) T) (Nat.le_of_lt_succ few) (by omega : 2 ≤ T.card)
  have total := card_sdiff_add_card_eq_card inc
  have cheap : nrxPart 6277 ^ 2 ≤ arnRatio X :=
    ecp_coarse size.le fun q qm => stl_lower D large shape cost q (sub (inc qm))
  have mid : nrxPart 15000 ^ 4 ≤ arnRatio (T \ X) := by
    apply ecp_coarse (by omega)
    intro q qm
    obtain ⟨inside,miss⟩ := mem_sdiff.mp qm
    exact le_of_not_gt fun lt => miss (sel (mem_filter.mpr ⟨inside,lt⟩))
  have split : arnRatio (T \ X) * arnRatio X = arnRatio T := prod_sdiff inc
  have first : nrxPart 15000 ^ 4 * nrxPart 6277 ^ 2 ≤ arnRatio T :=
    (mul_le_mul mid cheap (pow_nonneg (ner_part _) _)
      (prod_nonneg fun _ _ => by positivity)).trans split.le
  apply stl_numbers.2.2.2.1.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _
    (show 0 ≤ arnRatio sgnSet from prod_nonneg fun _ _ => by positivity)
  exact mul_le_mul first far (pow_nonneg (ner_part _) _) (prod_nonneg fun _ _ => by positivity)

/-- Take three below 15000. Among the remaining three, at most one
needs to be charged at the scale of the seventh prime. -/
theorem stl_product (six : T.card = 6) (tail : (T.filter fun q => 58000 ≤ q).card ≤ 1)
    (tiny : 3 ≤ (T.filter fun q => q < 15000).card)
    (le : ∀ q ∈ T, q ≤ 2^72) : (∏ q ∈ T, q) ≤ 58000^2 * 2^72 * 15000^3 := by
  obtain ⟨K,sel,three⟩ := exists_subset_card_eq tiny
  have pick : K ⊆ T := sel.trans (filter_subset _ _)
  have total := card_sdiff_add_card_eq_card pick
  have few : ((T \ K).filter fun q => 58000 ≤ q).card ≤ 1 :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans tail
  obtain ⟨X,sub,inc,size⟩ := exists_subsuperset_card_eq
    (filter_subset (fun q => 58000 ≤ q) (T \ K)) few (by omega : 1 ≤ (T \ K).card)
  have sz := card_sdiff_add_card_eq_card inc
  have two : ((T \ K) \ X).card = 2 := by omega
  have small : (∏ q ∈ K, q) ≤ 15000^3 := by
    calc
      _ ≤ ∏ _q ∈ K, 15000 := prod_le_prod' fun q qm => (mem_filter.mp (sel qm)).2.le
      _ = 15000^3 := by rw [prod_const,three]
  have mid : (∏ q ∈ (T \ K) \ X, q) ≤ 58000^2 := by
    calc
      _ ≤ ∏ _q ∈ (T \ K) \ X, 58000 := by
        apply prod_le_prod'
        intro q qm
        obtain ⟨inside,miss⟩ := mem_sdiff.mp qm
        exact le_of_not_gt fun lt => miss (sub (mem_filter.mpr ⟨inside,lt.le⟩))
      _ = 58000^2 := by rw [prod_const,two]
  have big : (∏ q ∈ X, q) ≤ 2^72 := by
    calc
      _ ≤ ∏ _q ∈ X, 2^72 := prod_le_prod' fun q m => le q (mem_sdiff.mp (inc m)).1
      _ = 2^72 := by rw [prod_const,size,pow_one]
  rw [←prod_sdiff (f := fun q : ℕ => q) pick,←prod_sdiff (f := fun q : ℕ => q) inc]
  exact Nat.mul_le_mul (Nat.mul_le_mul mid big) small

/-- There must be at least 38 outside primes. With exactly 37, move
seven factors into the denominator twice. The first bound forces five
of the six least remaining primes into the catalogue, and the second
makes the product interval too narrow for any sixth integer. -/
theorem stl_thirty_eight (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    38 ≤ (kdnOutside n S false).card := by
  let O := kdnOutside n S false
  let P := O \ sgnSet
  have sub : sgnSet ⊆ O := sgn_forced D large shape cost
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  change 38 ≤ O.card
  by_contra! few
  have prior : 37 ≤ O.card := rsv_complete D large shape cost
  have total : P.card + sgnSet.card = O.card := card_sdiff_add_card_eq_card sub
  have wsize : sgnSet.card = 18 := by decide
  have count : P.card = 19 := by omega
  obtain ⟨T,inc,six,order⟩ := rsv_first (show 6 ≤ P.card by omega)
  let Z := P \ T
  have sz : Z.card + T.card = P.card := card_sdiff_add_card_eq_card inc
  have size : Z.card = 13 := by omega
  have split : arnRatio T * arnRatio Z = arnRatio P := by
    rw [mul_comm]
    exact prod_sdiff inc
  have bound := (kdn_interval D large ha hb sub).2
  change arnRatio sgnSet * arnRatio P ≤ _ at bound
  rw [target, ←split] at bound
  have far : nrxPart (2^31) ^ 13 ≤ arnRatio Z := by
    apply ecp_coarse size.le
    intro p pm
    by_contra! tiny
    have cheap : (∏ q ∈ T, q) ≤ (2^31)^6 := by
      calc
        _ ≤ ∏ _q ∈ T, 2^31 := prod_le_prod' fun q qm => (order p pm q qm).trans tiny.le
        _ = (2^31)^6 := by rw [prod_const,six]
    apply stl_move D large shape cost count inc six pm
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul tiny.le cheap)).trans stl_numbers.1
  have tail := stl_small D large shape cost inc six far bound
  have three := stl_tiny D large shape cost inc six far bound
  have farther : nrxPart (2^72) ^ 13 ≤ arnRatio Z := by
    apply ecp_coarse size.le
    intro p pm
    by_contra! tiny
    have cheap := stl_product six tail three (fun q qm => (order p pm q qm).trans tiny.le)
    apply stl_move D large shape cost count inc six pm
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul tiny.le cheap)).trans stl_numbers.2.1
  have low : rsvLow / nrxPart 5323 < arnRatio P := by
    have all : arnRatio P * arnRatio sgnSet = arnRatio O := prod_sdiff sub
    have lt := (kdn_interval D large ha hb (show O ⊆ kdnOutside n S false from Subset.rfl)).1
    rw [target] at lt
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ arnRatio sgnSet from
      prod_nonneg fun _ _ => by positivity)
    rw [all,stl_numbers.2.2.2.2.1]
    exact lt
  have nn : 0 ≤ arnRatio T := prod_nonneg fun _ _ => by positivity
  have lo := low.trans_le (split.ge.trans (mul_le_of_le_one_right nn (arn_upper Z)))
  apply stl_gap D large shape cost inc six tail lo
  by_contra! bad
  apply stl_numbers.2.2.2.2.2.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _
    (show 0 ≤ arnRatio sgnSet from prod_nonneg fun _ _ => by positivity)
  exact mul_le_mul bad.le farther (pow_nonneg (ner_part _) _) nn

#print axioms stl_rows
#print axioms stl_scan
#print axioms stl_cover
#print axioms stl_price
#print axioms stl_gap
#print axioms stl_numbers
#print axioms stl_move
#print axioms stl_small
#print axioms stl_tiny
#print axioms stl_product
#print axioms stl_thirty_eight

end FiveSeedForest
