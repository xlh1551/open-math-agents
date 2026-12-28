import Rosemary53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n x y k L : ℕ} {S O T : Finset ℕ} {W : List ℕ} {r : ℚ}

/-- Outward rounding of the interval for at most five remaining factors. -/
def rsxLow : ℚ := 9991817624/10000000000
def rsxHigh : ℚ := 9991817625/10000000000

def rsxCut (p k x y : ℕ) : Bool :=
  (10000000000*x).blt (9991817624*y) ||
    (y*(p+1)^k*9991817625).blt (x*p^k*10000000000)

/-- At each row either skip it or take it once. The final comparison
permits arbitrarily chosen factors at or above 25000. -/
def rsxScan : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], k, x, y => rsxCut 25000 k x y
  | p::W, k, x, y => rsxCut p k x y ||
      (rsxScan W k x y && rsxScan W (k-1) (x*p) (y*(p+1)))

theorem rsx_cut (rep : gerRep x y r) (count : T.card ≤ k) (bound : ∀ q ∈ T, L ≤ q)
    (low : rsxLow ≤ r * arnRatio T) (high : r * arnRatio T ≤ rsxHigh) :
    rsxCut L k x y = false := by
  have rn : 0 ≤ r := by rw [←rep.2]; positivity
  have lo : rsxLow ≤ r := low.trans (mul_le_of_le_one_right rn (arn_upper T))
  have hi : r * nrxPart L ^ k ≤ rsxHigh :=
    (mul_le_mul_of_nonneg_left (ecp_coarse count bound) rn).trans high
  have a : gerRep 9991817624 10000000000 rsxLow := by norm_num [gerRep,rsxLow]
  have b : gerRep 9991817625 10000000000 rsxHigh := by norm_num [gerRep,rsxHigh]
  rw [rsxCut, ger_cmp a rep lo, ger_cmp (ger_mul rep (ger_pow (nmx_part L) k)) b hi,
    Bool.false_or]

/-- Any set meeting the interval leaves its path open. No hypothesis
about primality is needed in the scan. -/
theorem rsx_scan (order : W.Pairwise (· ≤ ·)) (cap : ∀ p ∈ W, p ≤ 25000)
    (cover : ∀ p ∈ T, p < 25000 → p ∈ W) (count : T.card ≤ k)
    (rep : gerRep x y r) (low : rsxLow ≤ r * arnRatio T)
    (high : r * arnRatio T ≤ rsxHigh) : rsxScan W k x y = false := by
  induction W generalizing T k x y r with
  | nil =>
    refine rsx_cut rep count ?_ low high
    intro q qm
    exact le_of_not_gt fun lt => List.not_mem_nil (cover q qm lt)
  | cons p W ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    have pc := cap p (List.mem_cons_self ..)
    have tc : ∀ q ∈ W, q ≤ 25000 := fun q m => cap q (List.mem_cons_of_mem _ m)
    have bound : ∀ q ∈ T, p ≤ q := by
      intro q qm
      by_cases lt : q < 25000
      · rcases List.mem_cons.mp (cover q qm lt) with same|rest
        · exact same.ge
        exact head q rest
      exact pc.trans (le_of_not_gt lt)
    rw [rsxScan, rsx_cut rep count bound low high, Bool.false_or]
    by_cases hit : p ∈ T
    · have back : ∀ q ∈ T.erase p, q < 25000 → q ∈ W := by
        intro q qm lt
        obtain ⟨ne,mem⟩ := mem_erase.mp qm
        exact (List.mem_cons.mp (cover q mem lt)).resolve_left ne
      have room : (T.erase p).card ≤ k-1 := by
        rw [card_erase_of_mem hit]
        omega
      have split : r * arnRatio T = r * nrxPart p * arnRatio (T.erase p) := by
        rw [mul_assoc]
        exact congrArg (r * ·) (mul_prod_erase T (fun q : ℕ => (q:ℚ)/(q+1)) hit).symm
      rw [split] at low high
      rw [ih tail tc back room (nmx_update rep p) low high, Bool.and_false]
    have back : ∀ q ∈ T, q < 25000 → q ∈ W := by
      intro q qm lt
      exact (List.mem_cons.mp (cover q qm lt)).resolve_left (fun e => hit (e ▸ qm))
    rw [ih tail tc back count rep low high, Bool.false_and]

def rsxTail : List ℕ :=
  [6277,6361,6781,6793,7207,8053,8191,9157,9241,9343,10111,10333,11551,12007,
   12553,12721,13567,13903,14173,14407,16111,16381,16411,16747,18313,18481,
   19423,21487,22153,23977,24007,24547]

def rsxG := 3343 :: rsxTail
def rsxH := [4663,5167,5323,5503,5623] ++ rsxTail

theorem rsx_rows :
    ∀ a ∈ nrxRows 25000 (nmxCatalogue false (ppvMasks false)),
      (a.1 < 6277 ∨ a.1 ∈ rsxG) ∧ (a.1 < 4663 ∨ a.1 ∈ rsxH) := by
  decide +kernel

theorem rsx_checks :
    (rsxG.Pairwise (· ≤ ·) ∧ (∀ p ∈ rsxG, p ≤ 25000) ∧ rsxScan rsxG 5 1 1 = true) ∧
      (rsxH.Pairwise (· ≤ ·) ∧ (∀ p ∈ rsxH, p ≤ 25000) ∧ rsxScan rsxH 5 1 1 = true) := by
  decide +kernel

theorem rsx_cover (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let P := kdnOutside n S false \ rsmSet
    (∀ q ∈ P, q < 25000 → q ∈ rsxG) ∨ (∀ q ∈ P, q < 25000 → q ∈ rsxH) := by
  intro P
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  obtain ⟨M,hit,_,all⟩ := nrx_complete D large shape cost ha
  have masks : M = ppvMasks false := ppv_unique false (_,M) hit vector
  subst M
  have filtered := (nmx_catalogues false hit).1
  have cover := ((all 25000 (by decide)).2 _ filtered).1
  rcases rsm_cases D large shape cost with g|h
  · left
    intro q qm lt
    obtain ⟨inside,miss⟩ := mem_sdiff.mp qm
    obtain ⟨C,member,_⟩ := cover q (mem_filter.mpr ⟨inside,lt⟩)
    rcases (rsx_rows _ member).1 with early|ok
    · have small : q ∈ nrxPrefix (kdnOutside n S false) 6277 := mem_filter.mpr ⟨inside,early⟩
      rw [g.1] at small
      rw [(mem_insert.mp small).resolve_right miss]
      exact List.mem_cons_self ..
    exact ok
  right
  intro q qm lt
  obtain ⟨inside,miss⟩ := mem_sdiff.mp qm
  obtain ⟨C,member,_⟩ := cover q (mem_filter.mpr ⟨inside,lt⟩)
  apply (rsx_rows _ member).2.resolve_left
  intro early
  exact miss (h.1 ▸ (show q ∈ nrxPrefix (kdnOutside n S false) 4663
    from mem_filter.mpr ⟨inside,early⟩))

theorem rsx_gap (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (sub : T ⊆ kdnOutside n S false \ rsmSet) (few : T.card ≤ 5)
    (low : rsxLow ≤ arnRatio T) (high : arnRatio T ≤ rsxHigh) : False := by
  have one : gerRep 1 1 1 := by norm_num [gerRep]
  rw [←one_mul (arnRatio T)] at low high
  rcases rsx_cover D large shape cost with g|h
  · obtain ⟨order,cap,ok⟩ := rsx_checks.1
    exact Bool.false_ne_true ((rsx_scan order cap (fun q qm => g q (sub qm))
      few one low high).symm.trans ok)
  obtain ⟨order,cap,ok⟩ := rsx_checks.2
  exact Bool.false_ne_true ((rsx_scan order cap (fun q qm => h q (sub qm))
    few one low high).symm.trans ok)

theorem rsx_numbers :
    let U := nrxU false (ppvVector false)
    (U / arnRatio rsmSet).den * (2^38)^(18-12) ≤ 2^377 ∧
    0 < arnRatio rsmSet ∧ rsxLow * arnRatio rsmSet ≤ U ∧
    U * (1+1/2^500) < arnRatio rsmSet * (rsxHigh * nrxPart (2^38) ^ 13) := by
  decide +kernel

/-- Thirty-five outside primes would leave at most five small factors
after reserving thirteen factors at least 2^38. Both catalogues reject
the necessary interval for the product of those small factors. -/
theorem rsx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    36 ≤ (kdnOutside n S false).card := by
  let O := kdnOutside n S false
  let P := O \ rsmSet
  have sub : rsmSet ⊆ O := rsm_forced D large shape cost
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  change 36 ≤ O.card
  by_contra! few
  have total : P.card + rsmSet.card = O.card := card_sdiff_add_card_eq_card sub
  have wsize : rsmSet.card = 17 := by decide
  have count : P.card ≤ 18 := by omega
  obtain ⟨numeric,pos,lower,strict⟩ := rsx_numbers
  have cap : (kdnU n S false / arnRatio rsmSet).den * (2^38)^(18-12) ≤ 2^377 := by
    rw [target]
    exact numeric
  have many := kdn_large D large shape ha hb sub count (Nat.two_pow_pos 38) cap
    kdn_thresholds.2.1
  obtain ⟨Z,sel,size⟩ := exists_subset_card_eq
    (show 13 ≤ (P.filter fun q => 2^38 ≤ q).card from many)
  have inc : Z ⊆ P := sel.trans (filter_subset _ _)
  let T := P \ Z
  have sz : T.card + Z.card = P.card := card_sdiff_add_card_eq_card inc
  have far : nrxPart (2^38) ^ 13 ≤ arnRatio Z :=
    ecp_coarse size.le (fun q qm => (mem_filter.mp (sel qm)).2)
  have split : arnRatio T * arnRatio Z = arnRatio P := prod_sdiff inc
  have low : rsxLow ≤ arnRatio P := by
    have all : arnRatio P * arnRatio rsmSet = arnRatio O := prod_sdiff sub
    have lt := (kdn_interval D large ha hb (show O ⊆ kdnOutside n S false from Subset.rfl)).1
    rw [target] at lt
    exact le_of_mul_le_mul_right (lower.trans (lt.le.trans all.ge)) pos
  have nn : 0 ≤ arnRatio T := prod_nonneg fun _ _ => by positivity
  have lo := low.trans (split.ge.trans (mul_le_of_le_one_right nn (arn_upper Z)))
  apply rsx_gap D large shape cost (T := T) sdiff_subset (by omega) lo
  by_contra! bad
  have bound := (kdn_interval D large ha hb sub).2
  rw [target] at bound
  apply strict.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _ pos.le
  exact (mul_le_mul bad.le far (pow_nonneg (ner_part _) _) nn).trans split.le

#print axioms rsx_cut
#print axioms rsx_scan
#print axioms rsx_rows
#print axioms rsx_checks
#print axioms rsx_cover
#print axioms rsx_gap
#print axioms rsx_numbers
#print axioms rsx_complete

end FiveSeedForest
