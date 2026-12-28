import Scabiosa53Paths

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S O P T : Finset ℕ} {A : List ℕ}

/-- Task 2084 takes four more primes before the row for 12721. -/
def scbL := true::false::false::false::false::false::true::true::false::true::false::sxfK
def scbSet : Finset ℕ := insert 12553 (insert 9241 (insert 9157 (insert 8053 sxfSet)))

theorem scb_record : sxfRecord 12721 (phxPoint scbL) sxfSet scbSet := by
  decide +kernel

theorem scb_front (start : phxLive O A sxfK)
    (reject : ∀ path, phxLive O A path → phxPiece path ≠ true) :
    phxLive O A scbL := by
  have take {P : List Bool} (ok : phxLive O A P) (skip : phxPiece (false::P) = true) :
      phxLive O A (true::P) :=
    (phx_next ok).resolve_left (fun m => reject _ m skip)
  have skip {P : List Bool} (ok : phxLive O A P) (taken : phxPiece (true::P) = true) :
      phxLive O A (false::P) :=
    (phx_next ok).resolve_right (fun m => reject _ m taken)
  have s36 := skip start psf13_t01651
  have s37 := take s36 psf13_t02261
  have s38 := skip s37 psf13_t02200
  have s39 := take s38 psf13_t02198
  have s40 := take s39 psf13_t02135
  have s41 := skip s40 psf13_t02094
  have s42 := skip s41 psf13_t02092
  have s43 := skip s42 psf13_t02090
  have s44 := skip s43 psf13_t02088
  have s45 := skip s44 psf13_t02086
  exact take s45 psf13_t02083

theorem scb_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    nrxPrefix (kdnOutside n S false) 12721 = scbSet ∧ phxPiece scbL ≠ true := by
  obtain ⟨A,_,_,start,reject⟩ := phx_start D large shape cost
  have live := scb_front (sxf_front start reject) reject
  exact ⟨sxf_exact (L := 12721) (node := phxPoint scbL) (A := A) (by decide)
    live (sxf_forced D large shape cost) scb_record,reject scbL live⟩

theorem scb_forced (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    scbSet ⊆ kdnOutside n S false := by
  rw [←(scb_cases D large shape cost).1]
  exact filter_subset _ _

/-- Product of the six factors added to the common seventeen. -/
def scbX : ℕ := 45533798204670475459
def scbY : ℕ := 45568798989625707136
def scbRate : ℚ := (scbX:ℚ)/scbY

theorem scb_numbers :
    let U := nrxU false (ppvVector false)
    let d := (U / arnRatio scbSet).den
    d * (2^71)^(15-12) ≤ 2^377 ∧
    d * (2^100)^(15-11) ≤ 2^759 ∧
    (rsvLow / scbRate) * arnRatio scbSet = U ∧
    U * (1+1/2^500) < arnRatio scbSet *
      (rsvHigh / scbRate * (nrxPart (2^71) ^ 1 * nrxPart (2^100) ^ 12)) ∧
    rsvHigh / scbRate < nrxPart 58000 ^ 2 ∧
    rsvScan stlRows 2 scbX scbY = true := by
  decide +kernel

/-- Select twelve factors above the larger cutoff, then one more
above the smaller cutoff. The two distinct cutoffs retain the precision
needed by the integer test. -/
theorem scb_select (a : 13 ≤ (P.filter fun q => 2^71 ≤ q).card)
    (b : 12 ≤ (P.filter fun q => 2^100 ≤ q).card) :
    ∃ Z ⊆ P, Z.card = 13 ∧
      nrxPart (2^71) ^ 1 * nrxPart (2^100) ^ 12 ≤ arnRatio Z := by
  obtain ⟨X,sel,num⟩ := exists_subset_card_eq b
  have small : X ⊆ P.filter fun q => 2^71 ≤ q := by
    intro p pm
    obtain ⟨inside,hi⟩ := mem_filter.mp (sel pm)
    exact mem_filter.mpr ⟨inside,(by decide : (2:ℕ)^71 ≤ 2^100).trans hi⟩
  obtain ⟨Z,inc,sub,size⟩ := exists_subsuperset_card_eq small (by omega) a
  have total := card_sdiff_add_card_eq_card inc
  have mid : nrxPart (2^71) ^ 1 ≤ arnRatio (Z \ X) :=
    ecp_coarse (by omega) fun q qm => (mem_filter.mp (sub (mem_sdiff.mp qm).1)).2
  have high : nrxPart (2^100) ^ 12 ≤ arnRatio X :=
    ecp_coarse num.le fun q qm => (mem_filter.mp (sel qm)).2
  have split : arnRatio (Z \ X) * arnRatio X = arnRatio Z := prod_sdiff inc
  exact ⟨Z,sub.trans (filter_subset _ _),size,
    (mul_le_mul mid high (pow_nonneg (ner_part _) _)
      (prod_nonneg fun _ _ => by positivity)).trans split.le⟩

theorem scb_gap (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sub : T ⊆ kdnOutside n S false \ scbSet) (two : T.card = 2)
    (low : rsvLow / scbRate < arnRatio T)
    (high : arnRatio T ≤ rsvHigh / scbRate) : False := by
  have tail : (T.filter fun q => 58000 ≤ q).card ≤ 1 := by
    by_contra! many
    have eq : (T.filter fun q => 58000 ≤ q) = T :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have floor : nrxPart 58000 ^ 2 ≤ arnRatio T := by
      apply ecp_coarse two.le
      intro p pm
      exact (mem_filter.mp (show p ∈ T.filter (fun q => 58000 ≤ q) by rw [eq]; exact pm)).2
    exact scb_numbers.2.2.2.2.1.not_ge (floor.trans high)
  have inc : T ⊆ kdnOutside n S false \ sgnSet := by
    intro p pm
    obtain ⟨inside,miss⟩ := mem_sdiff.mp (sub pm)
    exact mem_sdiff.mpr ⟨inside,fun h => miss ((by decide : sgnSet ⊆ scbSet) h)⟩
  have rep : gerRep scbX scbY scbRate := ⟨by decide,rfl⟩
  have pos : 0 < scbRate := by decide +kernel
  have lo := (div_lt_iff₀ pos).mp low
  have hi := (le_div_iff₀ pos).mp high
  rw [mul_comm (arnRatio T)] at lo hi
  exact Bool.false_ne_true ((rsv_scan stl_scan.1 stl_scan.2.1
    (fun q qm => stl_cover D large shape cost q (inc qm)) tail two (by decide)
    rep lo hi).symm.trans scb_numbers.2.2.2.2.2)

/-- With exactly 38 outside primes, 15 remain after the prefix.
The remaining pair must pass the two-factor integer test. -/
theorem scb_thirty_nine (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    39 ≤ (kdnOutside n S false).card := by
  let O := kdnOutside n S false
  let P := O \ scbSet
  have sub : scbSet ⊆ O := scb_forced D large shape cost
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  change 39 ≤ O.card
  by_contra! few
  have prior : 38 ≤ O.card := stl_thirty_eight D large shape cost
  have total : P.card + scbSet.card = O.card := card_sdiff_add_card_eq_card sub
  have wsize : scbSet.card = 23 := by decide
  have count : P.card = 15 := by omega
  have a : 13 ≤ (P.filter fun q => 2^71 ≤ q).card :=
    kdn_large (h := 377) (k := 12) D large shape ha hb sub count.le (Nat.two_pow_pos 71)
      (by rw [target]; exact scb_numbers.1) kdn_thresholds.2.1
  have b : 12 ≤ (P.filter fun q => 2^100 ≤ q).card :=
    kdn_large (h := 759) (k := 11) D large shape ha hb sub count.le (Nat.two_pow_pos 100)
      (by rw [target]; exact scb_numbers.2.1) kdn_thresholds.1
  obtain ⟨Z,inc,size,far⟩ := scb_select a b
  let T := P \ Z
  have sz : T.card + Z.card = P.card := card_sdiff_add_card_eq_card inc
  have two : T.card = 2 := by omega
  have split : arnRatio T * arnRatio Z = arnRatio P := prod_sdiff inc
  have low : rsvLow / scbRate < arnRatio P := by
    have all : arnRatio P * arnRatio scbSet = arnRatio O := prod_sdiff sub
    have lt := (kdn_interval D large ha hb (show O ⊆ kdnOutside n S false from Subset.rfl)).1
    rw [target] at lt
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ arnRatio scbSet from
      prod_nonneg fun _ _ => by positivity)
    rw [all,scb_numbers.2.2.1]
    exact lt
  have nn : 0 ≤ arnRatio T := prod_nonneg fun _ _ => by positivity
  have lo := low.trans_le (split.ge.trans (mul_le_of_le_one_right nn (arn_upper Z)))
  apply scb_gap D large shape cost sdiff_subset two lo
  by_contra! bad
  have bound := (kdn_interval D large ha hb sub).2
  change arnRatio scbSet * arnRatio P ≤ _ at bound
  rw [target,←split] at bound
  apply scb_numbers.2.2.2.1.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _
    (show 0 ≤ arnRatio scbSet from prod_nonneg fun _ _ => by positivity)
  exact mul_le_mul bad.le far
    (mul_nonneg (pow_nonneg (ner_part _) _) (pow_nonneg (ner_part _) _)) nn

theorem scb_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    let P := O \ scbSet
    nrxPrefix O 12721 = scbSet ∧ {8053,9157,9241,12553} ⊆ O ∧
      39 ≤ O.card ∧ O.card ≤ 42 ∧ 16 ≤ P.card ∧ P.card ≤ 19 ∧ phxPiece scbL ≠ true := by
  intro O P
  have sub : scbSet ⊆ O := scb_forced D large shape cost
  have total : P.card + scbSet.card = O.card := card_sdiff_add_card_eq_card sub
  have many : 39 ≤ O.card := scb_thirty_nine D large shape cost
  have cap : O.card ≤ 42 := (sgn_bounds D large shape cost).2.1
  rw [show scbSet.card = 23 by decide] at total
  obtain ⟨eq,pending⟩ := scb_cases D large shape cost
  exact ⟨eq,Subset.trans (by decide) sub,many,cap,by omega,by omega,pending⟩

#print axioms scb_record
#print axioms scb_front
#print axioms scb_cases
#print axioms scb_forced
#print axioms scb_numbers
#print axioms scb_select
#print axioms scb_gap
#print axioms scb_thirty_nine
#print axioms scb_complete

end FiveSeedForest
