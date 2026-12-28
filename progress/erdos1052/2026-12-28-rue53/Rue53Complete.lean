import Rosemary53ThirtySix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n k p x y : ℕ} {W : List ℕ} {S T : Finset ℕ} {r : ℚ}

/-- Exact lower endpoint and a rounded upper endpoint for the product
of the six least factors after the seventeen common ones. -/
def rsvA : ℕ := 542497643326587290280279869056612458137282509
def rsvB : ℕ := 542941898789436872465705819216136954359840768
def rsvC : ℕ := 160117042992577954877237774617482037492252512003126377435889035213
def rsvD : ℕ := 160248164061802492861513105487598581398385248409137781222993297408
def rsvLow : ℚ := (rsvA:ℚ)/rsvB
def rsvHigh : ℚ := (rsvC:ℚ)/rsvD

theorem rsv_low : gerRep rsvA rsvB rsvLow := ⟨by decide, rfl⟩
theorem rsv_high : gerRep rsvC rsvD rsvHigh := ⟨by decide, rfl⟩

def rsvOver (p k x y : ℕ) :=
  (y*(p+1)^k*rsvC).blt (x*p^k*rsvD)

def rsvNext (x y : ℕ) :=
  (rsvA*y)/(rsvB*x-rsvA*y)+1

def rsvLast (x y : ℕ) :=
  Bool.not ((rsvA*y).blt (rsvB*x)) || rsvOver (rsvNext x y) 1 x y

/-- If only one factor remains, test the least possible integer. Every
larger integer gives at least as large a product. -/
def rsvScan : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], k, x, y => if k = 1 then rsvLast x y else true
  | p::W, k, x, y =>
    if k = 1 then rsvLast x y
    else Bool.not ((rsvA*y).blt (rsvB*x)) || rsvOver p k x y ||
      (rsvScan W k x y && rsvScan W (k-1) (x*p) (y*(p+1)))

theorem rsv_over (rep : gerRep x y r) (count : T.card ≤ k) (floor : ∀ q ∈ T, p ≤ q)
    (high : r * arnRatio T ≤ rsvHigh) :
    rsvOver p k x y = false := by
  have rn : 0 ≤ r := by rw [←rep.2]; positivity
  have hi : r * nrxPart p ^ k ≤ rsvHigh :=
    (mul_le_mul_of_nonneg_left (ecp_coarse count floor) rn).trans high
  exact ger_cmp (ger_mul rep (ger_pow (nmx_part p) k)) rsv_high hi

theorem rsv_above (rep : gerRep x y r) (low : rsvLow < r * arnRatio T) :
    (rsvA*y).blt (rsvB*x) = true := by
  have rn : 0 ≤ r := by rw [←rep.2]; positivity
  rw [mul_comm rsvA, mul_comm rsvB]
  exact nmx_strict rsv_low rep (low.trans_le (mul_le_of_le_one_right rn (arn_upper T)))

theorem rsv_last (rep : gerRep x y r) (count : T.card = 1)
    (low : rsvLow < r * arnRatio T) (high : r * arnRatio T ≤ rsvHigh) :
    rsvLast x y = false := by
  have above := rsv_above rep low
  have floor : ∀ q ∈ T, rsvNext x y ≤ q := by
    obtain ⟨p,rfl⟩ := card_eq_one.mp count
    intro q qm
    rw [mem_singleton.mp qm]
    have price : arnRatio {p} = nrxPart p := by simp [arnRatio,nrxPart]
    rw [price] at low
    have strict : rsvA*y*(p+1) < rsvB*x*p := by
      rw [mul_assoc, mul_assoc, mul_comm rsvA, mul_comm rsvB]
      exact Nat.blt_eq.mp (nmx_strict rsv_low (nmx_update rep p) low)
    rw [Nat.mul_add, Nat.mul_one] at strict
    unfold rsvNext
    apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt (Nat.blt_eq.mp above))).mpr
    rw [mul_comm p, Nat.sub_mul]
    omega
  rw [rsvLast, above, Bool.not_true, Bool.false_or, rsv_over rep count.le floor high]

/-- At least five of six factors must lie below the catalogue cutoff.
The last one need not be in the catalogue. -/
theorem rsv_scan (order : W.Pairwise (· ≤ ·)) (cap : ∀ p ∈ W, p ≤ 58000)
    (cover : ∀ p ∈ T, p < 58000 → p ∈ W)
    (tail : (T.filter fun q => 58000 ≤ q).card ≤ 1)
    (count : T.card = k) (pos : 0 < k)
    (rep : gerRep x y r) (low : rsvLow < r * arnRatio T)
    (high : r * arnRatio T ≤ rsvHigh) : rsvScan W k x y = false := by
  induction W generalizing T k x y r with
  | nil =>
    have same : (T.filter fun q => 58000 ≤ q) = T := by
      apply filter_true_of_mem
      intro q qm
      exact le_of_not_gt fun lt => List.not_mem_nil (cover q qm lt)
    rw [same] at tail
    have one : k = 1 := by omega
    rw [rsvScan, if_pos one, rsv_last rep (count.trans one) low high]
  | cons p W ih =>
    by_cases one : k = 1
    · rw [rsvScan, if_pos one, rsv_last rep (count.trans one) low high]
    obtain ⟨head,sorted⟩ := List.pairwise_cons.mp order
    have pc := cap p (List.mem_cons_self ..)
    have tc : ∀ q ∈ W, q ≤ 58000 := fun q m => cap q (List.mem_cons_of_mem _ m)
    have floor : ∀ q ∈ T, p ≤ q := by
      intro q qm
      by_cases lt : q < 58000
      · rcases List.mem_cons.mp (cover q qm lt) with same|rest
        · exact same.ge
        exact head q rest
      exact pc.trans (le_of_not_gt lt)
    rw [rsvScan, if_neg one, rsv_above rep low, Bool.not_true, Bool.false_or,
      rsv_over rep count.le floor high, Bool.false_or]
    by_cases hit : p ∈ T
    · have back : ∀ q ∈ T.erase p, q < 58000 → q ∈ W := by
        intro q qm lt
        obtain ⟨ne,mem⟩ := mem_erase.mp qm
        exact (List.mem_cons.mp (cover q mem lt)).resolve_left ne
      have room : (T.erase p).card = k-1 := by rw [card_erase_of_mem hit,count]
      have fewer : ((T.erase p).filter fun q => 58000 ≤ q).card ≤ 1 :=
        (card_le_card (filter_subset_filter _ (erase_subset p T))).trans tail
      have split : r * arnRatio T = r * nrxPart p * arnRatio (T.erase p) := by
        rw [mul_assoc]
        exact congrArg (r * ·) (mul_prod_erase T (fun q : ℕ => (q:ℚ)/(q+1)) hit).symm
      rw [split] at low high
      rw [ih sorted tc back fewer room (by omega) (nmx_update rep p) low high, Bool.and_false]
    have back : ∀ q ∈ T, q < 58000 → q ∈ W := by
      intro q qm lt
      exact (List.mem_cons.mp (cover q qm lt)).resolve_left (fun e => hit (e ▸ qm))
    rw [ih sorted tc back tail count pos rep low high, Bool.false_and]

def rsvTail := rsxTail ++
  [25111,25447,26713,27127,27763,28813,30271,30931,32077,32911,33493,42193,42697,
   44383,44917,44983,46093,47743,49057,49927,50221,50893,52201,53503,55351,57037]
def rsvG := 3343 :: rsvTail
def rsvH := [4663,5167,5323,5503,5623] ++ rsvTail

theorem rsv_rows :
    ∀ a ∈ nrxRows 58000 (nmxCatalogue false (ppvMasks false)),
      (a.1 < 6277 ∨ a.1 ∈ rsvG) ∧ (a.1 < 4663 ∨ a.1 ∈ rsvH) := by
  decide +kernel

theorem rsv_g : rsvG.Pairwise (· ≤ ·) ∧ (∀ p ∈ rsvG, p ≤ 58000) ∧
    rsvScan rsvG 6 1 1 = true := by
  decide +kernel

theorem rsv_h : rsvH.Pairwise (· ≤ ·) ∧ (∀ p ∈ rsvH, p ≤ 58000) ∧
    rsvScan rsvH 6 1 1 = true := by
  decide +kernel

theorem rsv_cover (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let P := kdnOutside n S false \ rsmSet
    (∀ q ∈ P, q < 58000 → q ∈ rsvG) ∨ (∀ q ∈ P, q < 58000 → q ∈ rsvH) := by
  intro P
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  obtain ⟨M,hit,_,all⟩ := nrx_complete D large shape cost ha
  have masks : M = ppvMasks false := ppv_unique false (_,M) hit vector
  subst M
  have filtered := (nmx_catalogues false hit).1
  have cover := ((all 58000 (by decide)).2 _ filtered).1
  rcases rsm_cases D large shape cost with g|h
  · left
    intro q qm lt
    obtain ⟨inside,miss⟩ := mem_sdiff.mp qm
    obtain ⟨C,member,_⟩ := cover q (mem_filter.mpr ⟨inside,lt⟩)
    rcases (rsv_rows _ member).1 with early|ok
    · have small : q ∈ nrxPrefix (kdnOutside n S false) 6277 := mem_filter.mpr ⟨inside,early⟩
      rw [g.1] at small
      rw [(mem_insert.mp small).resolve_right miss]
      exact List.mem_cons_self ..
    exact ok
  right
  intro q qm lt
  obtain ⟨inside,miss⟩ := mem_sdiff.mp qm
  obtain ⟨C,member,_⟩ := cover q (mem_filter.mpr ⟨inside,lt⟩)
  apply (rsv_rows _ member).2.resolve_left
  intro early
  exact miss (h.1 ▸ (show q ∈ nrxPrefix (kdnOutside n S false) 4663
    from mem_filter.mpr ⟨inside,early⟩))

theorem rsv_gap (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sub : T ⊆ kdnOutside n S false \ rsmSet) (six : T.card = 6)
    (tail : (T.filter fun q => 58000 ≤ q).card ≤ 1)
    (low : rsvLow < arnRatio T) (high : arnRatio T ≤ rsvHigh) : False := by
  have one : gerRep 1 1 1 := by norm_num [gerRep]
  rw [←one_mul (arnRatio T)] at low high
  rcases rsv_cover D large shape cost with g|h
  · obtain ⟨order,cap,ok⟩ := rsv_g
    exact Bool.false_ne_true ((rsv_scan order cap (fun q qm => g q (sub qm))
      tail six (by decide) one low high).symm.trans ok)
  obtain ⟨order,cap,ok⟩ := rsv_h
  exact Bool.false_ne_true ((rsv_scan order cap (fun q qm => h q (sub qm))
    tail six (by decide) one low high).symm.trans ok)

variable {P Z : Finset ℕ}

/-- Select the first k elements, ordered only across the partition. -/
theorem rsv_first (size : k ≤ P.card) :
    ∃ T ⊆ P, T.card = k ∧ ∀ p ∈ P \ T, ∀ q ∈ T, q ≤ p := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ k ih =>
    obtain ⟨T,sub,num,order⟩ := ih ((Nat.le_succ k).trans size)
    have total := card_sdiff_add_card_eq_card sub
    have ne : (P \ T).Nonempty := card_pos.mp (by omega)
    let a := (P \ T).min' ne
    obtain ⟨inside,miss⟩ := mem_sdiff.mp (min'_mem (P \ T) ne)
    refine ⟨insert a T,insert_subset inside sub,?_,?_⟩
    · rw [card_insert_of_notMem miss,num]
    intro p pm q qm
    obtain ⟨po,no⟩ := mem_sdiff.mp pm
    have rest : p ∈ P \ T := mem_sdiff.mpr ⟨po,fun m => no (mem_insert_of_mem m)⟩
    rcases mem_insert.mp qm with rfl|prior
    · exact min'_le _ _ rest
    exact order p rest q prior

theorem rsv_numbers :
    let U := nrxU false (ppvVector false)
    let d := (U / arnRatio rsmSet).den
    d * (2^32 * (2^32)^6) ≤ 2^377 ∧
    d * (2^74 * (2^74 * 58000^5)) ≤ 2^377 ∧
    U * (1+1/2^500) < arnRatio rsmSet *
      (arnRatio rsmExtra * nrxPart 5503 ^ 1 * nrxPart 58000 ^ 2 * nrxPart (2^32) ^ 13) ∧
    rsvLow * arnRatio rsmSet = U ∧
    U * (1+1/2^500) < arnRatio rsmSet * (rsvHigh * nrxPart (2^74) ^ 13) := by
  decide +kernel

/-- Moving a seventh factor along with the least six must exceed
the limit for twelve remaining factors. -/
theorem rsv_move (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (count : (kdnOutside n S false \ rsmSet).card = 19)
    (sub : T ⊆ kdnOutside n S false \ rsmSet) (six : T.card = 6)
    (mem : p ∈ (kdnOutside n S false \ rsmSet) \ T)
    (cap : (nrxU false (ppvVector false) / arnRatio rsmSet).den *
      (p * ∏ q ∈ T, q) ≤ 2^377) : False := by
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  have forced := rsm_forced D large shape cost
  have core : {17,19,53,79} ⊆ cynH S false := by rw [shape]; decide
  obtain ⟨A,eq⟩ := kdn_cancel D large ha hb forced
  obtain ⟨inside,miss⟩ := mem_sdiff.mp mem
  have inc : insert p T ⊆ kdnOutside n S false \ rsmSet := insert_subset inside sub
  have room : (kdnU n S false / arnRatio rsmSet).den * (∏ q ∈ insert p T, q) ≤ 2^377 := by
    rw [target,prod_insert miss]
    exact cap
  have many := kdn_move D large shape (cyn_sub S false) core
    (sdiff_subset.trans sdiff_subset) (Rat.den_pos _) eq inc room kdn_thresholds.2.1
  have total := card_sdiff_add_card_eq_card inc
  rw [card_insert_of_notMem miss, six, count] at total
  change 12 < ((kdnOutside n S false \ rsmSet) \ insert p T).card at many
  omega

/-- If two of the six least factors reach 58000 then the four-factor
comparison from Rosemary already contradicts the upper bound. -/
theorem rsv_small (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sub : T ⊆ kdnOutside n S false \ rsmSet) (six : T.card = 6)
    (far : nrxPart (2^32) ^ 13 ≤ arnRatio Z)
    (bound : arnRatio rsmSet * (arnRatio T * arnRatio Z) ≤
      nrxU false (ppvVector false) * (1+1/2^500)) :
    (T.filter fun q => 58000 ≤ q).card ≤ 1 := by
  by_contra! many
  obtain ⟨X,sel,size⟩ := exists_subset_card_eq
    (show 2 ≤ (T.filter fun q => 58000 ≤ q).card from many)
  have inc := sel.trans (filter_subset _ _)
  have total := card_sdiff_add_card_eq_card inc
  have cheap := rsm_price D large shape cost (T := T \ X)
    (sdiff_subset.trans sub) (by omega)
  have mid : nrxPart 58000 ^ 2 ≤ arnRatio X :=
    ecp_coarse size.le fun q qm => (mem_filter.mp (sel qm)).2
  have split : arnRatio (T \ X) * arnRatio X = arnRatio T := prod_sdiff inc
  have first : arnRatio rsmExtra * nrxPart 5503 ^ 1 * nrxPart 58000 ^ 2 ≤ arnRatio T :=
    (mul_le_mul cheap mid (pow_nonneg (ner_part _) _)
      (prod_nonneg fun _ _ => by positivity)).trans split.le
  apply rsv_numbers.2.2.1.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _
    (show 0 ≤ arnRatio rsmSet from prod_nonneg fun _ _ => by positivity)
  exact mul_le_mul first far (pow_nonneg (ner_part _) _) (prod_nonneg fun _ _ => by positivity)

/-- Five factors below 58000 leave only one factor of the six to be
charged at the same scale as any seventh factor. -/
theorem rsv_product (six : T.card = 6) (tail : (T.filter fun q => 58000 ≤ q).card ≤ 1)
    (le : ∀ q ∈ T, q ≤ 2^74) : (∏ q ∈ T, q) ≤ 2^74 * 58000^5 := by
  obtain ⟨X,sub,inc,size⟩ := exists_subsuperset_card_eq
    (filter_subset (fun q => 58000 ≤ q) T) tail (by omega : 1 ≤ T.card)
  have total := card_sdiff_add_card_eq_card inc
  have five : (T \ X).card = 5 := by omega
  have small : (∏ q ∈ T \ X, q) ≤ 58000^5 := by
    calc
      _ ≤ ∏ _q ∈ T \ X, 58000 := by
        apply prod_le_prod'
        intro q qm
        obtain ⟨inside,miss⟩ := mem_sdiff.mp qm
        exact le_of_not_gt fun lt => miss (sub (mem_filter.mpr ⟨inside,lt.le⟩))
      _ = 58000^5 := by rw [prod_const,five]
  have big : (∏ q ∈ X, q) ≤ 2^74 := by
    calc
      _ ≤ ∏ _q ∈ X, 2^74 := prod_le_prod' fun q m => le q (inc m)
      _ = 2^74 := by rw [prod_const,size,pow_one]
  rw [mul_comm, ←prod_sdiff (f := fun q : ℕ => q) inc]
  exact Nat.mul_le_mul small big

/-- There must be at least 37 outside primes. With exactly 36, move
seven factors into the denominator twice. The first bound forces five
of the six least remaining primes into the catalogue, and the second
makes the product interval too narrow for any sixth integer. -/
theorem rsv_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    37 ≤ (kdnOutside n S false).card := by
  let O := kdnOutside n S false
  let P := O \ rsmSet
  have sub : rsmSet ⊆ O := rsm_forced D large shape cost
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  change 37 ≤ O.card
  by_contra! few
  have prior : 36 ≤ O.card := rsx_complete D large shape cost
  have total : P.card + rsmSet.card = O.card := card_sdiff_add_card_eq_card sub
  have wsize : rsmSet.card = 17 := by decide
  have count : P.card = 19 := by omega
  obtain ⟨T,inc,six,order⟩ := rsv_first (show 6 ≤ P.card by omega)
  let Z := P \ T
  have sz : Z.card + T.card = P.card := card_sdiff_add_card_eq_card inc
  have size : Z.card = 13 := by omega
  have split : arnRatio T * arnRatio Z = arnRatio P := by
    rw [mul_comm]
    exact prod_sdiff inc
  have bound := (kdn_interval D large ha hb sub).2
  change arnRatio rsmSet * arnRatio P ≤ _ at bound
  rw [target, ←split] at bound
  have far : nrxPart (2^32) ^ 13 ≤ arnRatio Z := by
    apply ecp_coarse size.le
    intro p pm
    by_contra! tiny
    have cheap : (∏ q ∈ T, q) ≤ (2^32)^6 := by
      calc
        _ ≤ ∏ _q ∈ T, 2^32 := prod_le_prod' fun q qm => (order p pm q qm).trans tiny.le
        _ = (2^32)^6 := by rw [prod_const,six]
    apply rsv_move D large shape cost count inc six pm
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul tiny.le cheap)).trans rsv_numbers.1
  have tail := rsv_small D large shape cost inc six far bound
  have farther : nrxPart (2^74) ^ 13 ≤ arnRatio Z := by
    apply ecp_coarse size.le
    intro p pm
    by_contra! tiny
    have cheap := rsv_product six tail (fun q qm => (order p pm q qm).trans tiny.le)
    apply rsv_move D large shape cost count inc six pm
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul tiny.le cheap)).trans rsv_numbers.2.1
  have low : rsvLow < arnRatio P := by
    have all : arnRatio P * arnRatio rsmSet = arnRatio O := prod_sdiff sub
    have lt := (kdn_interval D large ha hb (show O ⊆ kdnOutside n S false from Subset.rfl)).1
    rw [target] at lt
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ arnRatio rsmSet from
      prod_nonneg fun _ _ => by positivity)
    rw [all,rsv_numbers.2.2.2.1]
    exact lt
  have nn : 0 ≤ arnRatio T := prod_nonneg fun _ _ => by positivity
  have lo := low.trans_le (split.ge.trans (mul_le_of_le_one_right nn (arn_upper Z)))
  apply rsv_gap D large shape cost inc six tail lo
  by_contra! bad
  apply rsv_numbers.2.2.2.2.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _
    (show 0 ≤ arnRatio rsmSet from prod_nonneg fun _ _ => by positivity)
  exact mul_le_mul bad.le farther (pow_nonneg (ner_part _) _) nn

#print axioms rsv_low
#print axioms rsv_high
#print axioms rsv_over
#print axioms rsv_above
#print axioms rsv_last
#print axioms rsv_scan
#print axioms rsv_rows
#print axioms rsv_g
#print axioms rsv_h
#print axioms rsv_cover
#print axioms rsv_gap
#print axioms rsv_first
#print axioms rsv_numbers
#print axioms rsv_move
#print axioms rsv_small
#print axioms rsv_product
#print axioms rsv_complete

end FiveSeedForest
