import Quince53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n f L : ℕ} {S T F : Finset ℕ}

theorem rnc_rows :
    ∀ x ∈ nrxRows 5167 (nmxCatalogue false (ppvMasks false)),
      x.1 < 4663 ∨ x.1 ∈ ({4663} : Finset ℕ) := by
  decide +kernel

/-- Between the end of prefix E and the next row at 5167, the only
possible additional outside prime is 4663. -/
theorem rnc_cover (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    ∀ p ∈ O \ nrxPrefix O 4663, p < 5167 → p ∈ ({4663} : Finset ℕ) := by
  intro O p pm low
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  obtain ⟨M,hit,_,all⟩ := nrx_complete D large shape cost ha
  have masks : M = ppvMasks false := ppv_unique false (_,M) hit vector
  subst M
  have filtered := (nmx_catalogues false hit).1
  have cover := ((all 5167 (by decide)).2 _ filtered).1
  have below := nrx_lower O 4663 p pm
  obtain ⟨C,member,_⟩ := cover p (mem_filter.mpr ⟨(mem_sdiff.mp pm).1,low⟩)
  exact (rnc_rows _ member).resolve_left below.not_gt

/-- Bound the ratio of a set T using a cover F of all its elements
below L. Each unused member of F can pay for one element at least L. -/
theorem rnc_price (count : T.card ≤ F.card + f)
    (cover : ∀ p ∈ T, p < L → p ∈ F)
    (small : ∀ p ∈ F, nrxPart p ≤ nrxPart L) :
    arnRatio F * nrxPart L ^ f ≤ arnRatio T := by
  let J := T ∩ F
  have left : J ⊆ T := inter_subset_left
  have right : J ⊆ F := inter_subset_right
  have first := card_sdiff_add_card_eq_card left
  have second := card_sdiff_add_card_eq_card right
  have room : (T \ J).card ≤ (F \ J).card + f := by omega
  have far : nrxPart L ^ ((F \ J).card+f) ≤ arnRatio (T \ J) := by
    apply ecp_coarse room
    intro p pm
    obtain ⟨inside,miss⟩ := mem_sdiff.mp pm
    exact le_of_not_gt fun lt => miss (mem_inter.mpr ⟨inside,cover p inside lt⟩)
  have near : arnRatio (F \ J) ≤ nrxPart L ^ (F \ J).card := by
    unfold arnRatio
    rw [←prod_const]
    exact prod_le_prod (fun _ _ => by positivity) (fun p pm => small p (mem_sdiff.mp pm).1)
  have part : arnRatio (F \ J) * arnRatio J = arnRatio F := prod_sdiff right
  have rest : arnRatio (T \ J) * arnRatio J = arnRatio T := prod_sdiff left
  have nn : 0 ≤ arnRatio J := prod_nonneg fun _ _ => by positivity
  rw [←part, mul_right_comm, ←rest]
  apply mul_le_mul_of_nonneg_right _ nn
  apply le_trans (mul_le_mul_of_nonneg_right near (pow_nonneg (ner_part _) _))
  rw [←pow_add]
  exact far

theorem rnc_numbers :
    let U := nrxU false (ppvVector false)
    (U / arnRatio qncSetE).den * (2^41)^(17-12) ≤ 2^377 ∧
      U * (1+1/2^500) <
        arnRatio qncSetE * (arnRatio {4663} * nrxPart 5167 ^ 3 * nrxPart (2^41) ^ 13) := by
  decide +kernel

/-- At most 35 outside primes would leave at most 17 after prefix E.
The reduced denominator then forces thirteen of them above or at 2^41,
leaving at most four other factors in the ratio. -/
theorem rnc_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (row : nrxPrefix (kdnOutside n S false) 4663 = qncSetE) :
    36 ≤ (kdnOutside n S false).card := by
  let O := kdnOutside n S false
  let W := nrxPrefix O 4663
  let P := O \ W
  have sub : W ⊆ O := filter_subset _ _
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  change W = qncSetE at row
  change 36 ≤ O.card
  by_contra! few
  have total : P.card + W.card = O.card := card_sdiff_add_card_eq_card sub
  have wsize : W.card = 18 := by rw [row]; decide
  have count : P.card ≤ 17 := by omega
  have cap : (kdnU n S false / arnRatio W).den * (2^41)^(17-12) ≤ 2^377 := by
    rw [target, row]
    exact rnc_numbers.1
  have many := kdn_large D large shape ha hb sub count (Nat.two_pow_pos 41) cap
    kdn_thresholds.2.1
  obtain ⟨Z,sel,size⟩ := exists_subset_card_eq
    (show 13 ≤ (P.filter fun q => 2^41 ≤ q).card from many)
  have inc : Z ⊆ P := sel.trans (filter_subset _ _)
  have sz : (P \ Z).card + Z.card = P.card := card_sdiff_add_card_eq_card inc
  have far : nrxPart (2^41) ^ 13 ≤ arnRatio Z :=
    ecp_coarse size.le (fun q qm => (mem_filter.mp (sel qm)).2)
  have mid : arnRatio {4663} * nrxPart 5167 ^ 3 ≤ arnRatio (P \ Z) :=
    rnc_price (by rw [card_singleton]; omega)
      (fun q qm => rnc_cover D large shape cost q (mem_sdiff.mp qm).1)
      (by decide +kernel)
  have split : arnRatio (P \ Z) * arnRatio Z = arnRatio P := prod_sdiff inc
  have bound := (kdn_interval D large ha hb sub).2
  rw [target] at bound
  have strict := rnc_numbers.2
  rw [←row] at strict
  apply strict.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ arnRatio W from prod_nonneg fun _ _ => by positivity)
  exact (mul_le_mul mid far (pow_nonneg (ner_part _) _)
    (prod_nonneg fun _ _ => by positivity)).trans split.le

#print axioms rnc_rows
#print axioms rnc_cover
#print axioms rnc_price
#print axioms rnc_numbers
#print axioms rnc_count

end FiveSeedForest
