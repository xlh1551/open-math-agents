import Poppy53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n f : ℕ} {S O T : Finset ℕ}

/-- The only possible further vertices through 3391 after the twelve
prefix rows. Some of these may also conflict with the actual mask. -/
def ptxExtra : Finset ℕ := {1291,1801,1933,2311,2887,3001,3343,3391}

theorem ptx_rows :
    ∀ x ∈ nrxRows 3392 (nmxCatalogue false (ppvMasks false)),
      x.1 < 1214 ∨ x.1 ∈ ptxExtra ∨ 37 ∣ x.1+1 ∨ 1627 ∈ x.2.2 := by
  decide +kernel

/-- The shift of 73 consumes 37. A later shift cannot use it again,
even indirectly via the otherwise admissible vertex 1627. -/
theorem ptx_cover (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    ∀ p ∈ O \ nrxPrefix O 1214, p < 3392 → p ∈ ptxExtra := by
  intro O p pm low
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  obtain ⟨M,hit,_,all⟩ := nrx_complete D large shape cost ha
  have masks : M = ppvMasks false := ppv_unique false (_,M) hit vector
  subst M
  have filtered := (nmx_catalogues false hit).1
  have cover := ((all 3392 (by decide)).2 _ filtered).1
  have forced := phx_forced D large shape cost
  have first : 37 ∈ O := forced (by decide)
  have used : 73 ∈ O := forced (by decide)
  have busy (q : ℕ) (qm : q ∈ O) (dv : 37 ∣ q+1) : q = 73 :=
    lvd_unique D qm used first dv (by decide)
  have below := nrx_lower O 1214 p pm
  have po := (mem_sdiff.mp pm).1
  obtain ⟨C,member,kids⟩ := cover p (mem_filter.mpr ⟨po,low⟩)
  have choices : p < 1214 ∨ p ∈ ptxExtra ∨ 37 ∣ p+1 ∨ 1627 ∈ C := ptx_rows _ member
  rcases choices with early|allowed|direct|indirect
  · exact (below.not_gt early).elim
  · exact allowed
  · have eq := busy p po direct
    omega
  have eq := busy 1627 (mem_filter.mp (kids 1627 indirect).1).1 (by decide)
  omega

/-- Price any subset of at most eight plus f further primes by using
all eight small possibilities and charging every extra slot at 3392.
An unused small vertex is replaced by a factor no smaller than its own. -/
theorem ptx_price (count : T.card ≤ 8+f)
    (cover : ∀ p ∈ T, p < 3392 → p ∈ ptxExtra) :
    arnRatio ptxExtra * nrxPart 3392 ^ f ≤ arnRatio T := by
  let J := T ∩ ptxExtra
  have left : J ⊆ T := inter_subset_left
  have right : J ⊆ ptxExtra := inter_subset_right
  have first := card_sdiff_add_card_eq_card left
  have second := card_sdiff_add_card_eq_card right
  have eight : ptxExtra.card = 8 := by decide
  have room : (T \ J).card ≤ (ptxExtra \ J).card + f := by omega
  have far : nrxPart 3392 ^ ((ptxExtra \ J).card+f) ≤ arnRatio (T \ J) := by
    apply ecp_coarse room
    intro p pm
    obtain ⟨inside,miss⟩ := mem_sdiff.mp pm
    exact le_of_not_gt fun lt => miss (mem_inter.mpr ⟨inside,cover p inside lt⟩)
  have near : arnRatio (ptxExtra \ J) ≤ nrxPart 3392 ^ (ptxExtra \ J).card := by
    unfold arnRatio
    rw [←prod_const]
    exact prod_le_prod (fun _ _ => by positivity)
      (fun p pm => (show ∀ q ∈ ptxExtra, nrxPart q ≤ nrxPart 3392 by decide +kernel)
        p (mem_sdiff.mp pm).1)
  have part : arnRatio (ptxExtra \ J) * arnRatio J = arnRatio ptxExtra := prod_sdiff right
  have rest : arnRatio (T \ J) * arnRatio J = arnRatio T := prod_sdiff left
  have nn : 0 ≤ arnRatio J := prod_nonneg fun _ _ => by positivity
  rw [←part, mul_right_comm, ←rest]
  apply mul_le_mul_of_nonneg_right _ nn
  apply le_trans (mul_le_mul_of_nonneg_right near (pow_nonneg (ner_part _) _))
  rw [←pow_add]
  exact far

/-- The respective residual cardinality caps in the contradiction
argument are 21 and 24. They give a common cutoff of 2^22. -/
theorem ptx_numbers :
    ∀ z ∈ ([(phxSetA,0),(phxSetC,3)] : List (Finset ℕ × ℕ)),
      let U := nrxU false (ppvVector false)
      (U / arnRatio z.1).den * (2^22)^(21+z.2-12) ≤ 2^377 ∧
      U * (1+1/2^500) <
        arnRatio z.1 * (arnRatio ptxExtra * nrxPart 3392 ^ z.2 * nrxPart (2^22) ^ 13) := by
  decide +kernel

theorem ptx_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (row : (nrxPrefix (kdnOutside n S false) 1214, f) ∈ [(phxSetA,0),(phxSetC,3)]) :
    let O := kdnOutside n S false
    (nrxPrefix O 1214).card + 22 + f ≤ O.card := by
  intro O
  let W := nrxPrefix O 1214
  let P := O \ W
  have sub : W ⊆ O := filter_subset _ _
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  have target : kdnU n S false = nrxU false (ppvVector false) := by
    rw [←nrx_index D shape, vector]
  by_contra! few
  have total : P.card + W.card = O.card := card_sdiff_add_card_eq_card sub
  have count : P.card ≤ 21+f := by change O.card < W.card + 22 + f at few; omega
  have numeric := ptx_numbers (W,f) row
  have cap : (kdnU n S false / arnRatio W).den * (2^22)^(21+f-12) ≤ 2^377 := by
    rw [target]
    exact numeric.1
  have many := kdn_large D large shape ha hb sub count (Nat.two_pow_pos 22) cap
    kdn_thresholds.2.1
  obtain ⟨Z,sel,size⟩ := exists_subset_card_eq
    (show 13 ≤ (P.filter fun q => 2^22 ≤ q).card from many)
  have inc : Z ⊆ P := sel.trans (filter_subset _ _)
  have sz : (P \ Z).card + Z.card = P.card := card_sdiff_add_card_eq_card inc
  have far : nrxPart (2^22) ^ 13 ≤ arnRatio Z :=
    ecp_coarse size.le (fun q qm => (mem_filter.mp (sel qm)).2)
  have mid : arnRatio ptxExtra * nrxPart 3392 ^ f ≤ arnRatio (P \ Z) :=
    ptx_price (by omega) (fun q qm => ptx_cover D large shape cost q (mem_sdiff.mp qm).1)
  have split : arnRatio (P \ Z) * arnRatio Z = arnRatio P := prod_sdiff inc
  have bound := (kdn_interval D large ha hb sub).2
  rw [target] at bound
  apply numeric.2.not_ge
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ arnRatio W from prod_nonneg fun _ _ => by positivity)
  exact (mul_le_mul mid far (pow_nonneg (ner_part _) _)
    (prod_nonneg fun _ _ => by positivity)).trans split.le

#print axioms ptx_rows
#print axioms ptx_cover
#print axioms ptx_price
#print axioms ptx_numbers
#print axioms ptx_count

end FiveSeedForest
