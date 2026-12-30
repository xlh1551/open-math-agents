import Zinnia53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 80000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 20000

def zzpRows : List MyxRow :=
  (nmxCatalogue false [tlxU]).filter fun x => !(trfKeys.contains x.1)

theorem zzp_filter : myxFilter false [tlxU] (nmxCatalogue false [tlxU]) := by
  decide +kernel

theorem zzp_table : nmxTable 58000 zzpRows (nmxBuild 58000 zzpRows) = true := by
  decide +kernel

theorem zzp_sorted : zzpRows.Pairwise (fun x y => x.1 < y.1) :=
  List.Pairwise.filter _ zzp_filter.1

variable {n : ℕ} {S : Finset ℕ}

/-- At this index Silene supplies the whole Myrtle catalogue. Removing the
forced prefix leaves the optional vertices and all their child conditions. -/
theorem zzp_catalogue (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    let W := nrxPrefix (kdnOutside n S false) 58000
    trfBase ⊆ W ∧ nerPending W (W \ trfBase) zzpRows := by
  intro W
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have dis : Disjoint tlxU.toFinset (kdnOutside n S false) :=
    (tlx_select D large cost at60 ha).2.2
  have full := sli_full D shape ha hb (by decide : 7 ∈ tlxU ∧ 31 ∈ tlxU) dis
  have cover : myxCover W (nmxCatalogue false [tlxU]) :=
    myx_filter full (A := tlxU) (by simp) (dis.mono_right (filter_subset _ _))
      (fun _ _ on => (Bool.false_ne_true on).elim) zzp_filter
  constructor
  · intro p pm
    exact mem_filter.mpr ⟨trf_force D large cost at60 pm,
      (trf_size.2 p pm).trans (by decide : 2887 < 58000)⟩
  intro p pm
  obtain ⟨m, miss⟩ := mem_sdiff.mp pm
  obtain ⟨C,row,kids⟩ := cover p m
  refine ⟨C, List.mem_filter.mpr ⟨row, ?_⟩, kids⟩
  simpa [List.contains_iff_mem, trfBase] using miss

/-- K slots are put aside at R. All remaining slots beyond the catalogue
are priced at 58,000. The reserve may be changed without changing the table. -/
def zzpTests (K R : ℕ) (W : Finset ℕ) : Prop :=
  let c := ∑ p ∈ W, branchCost p
  let r := arnRatio W
  c + K ≤ 55 ∧ nrxU false tmxH50.1 < r ∧
    r * (nrxPart 58000^(55-c-K) * nrxPart R^K) ≤ nrxU false tmxH50.1 * (1+1/2^500)

theorem zzp_tests {k R : ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (cut : 58000 ≤ R)
    (many : k < ((kdnOutside n S false \ trfBase).filter fun p => R ≤ p).card) :
    zzpTests (k+1) R (nrxPrefix (kdnOutside n S false) 58000) := by
  let O := kdnOutside n S false
  let W := nrxPrefix O 58000
  let c := ∑ p ∈ W, branchCost p
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have sub : W ⊆ kdnOutside n S false := filter_subset _ _
  have budget := kdn_budget D hb sub
  have count : (O \ W).card ≤ 55-c := by
    change c + 0 + (5 + (O \ W).card) ≤ kdnM n S at budget
    omega
  have far : k < ((O \ W).filter fun p => R ≤ p).card := by
    apply many.trans_le
    apply card_le_card
    intro p pm
    obtain ⟨member, big⟩ := mem_filter.mp pm
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp member).1, fun m =>
      (mem_filter.mp m).2.not_ge (cut.trans big)⟩, big⟩
  obtain ⟨space, floor⟩ := kdn_floor count (nrx_lower O 58000) far
  obtain ⟨strict, upper⟩ := kdn_interval D large ha hb sub
  rw [tgn_target D large cost at60] at strict upper
  have nn : 0 ≤ arnRatio W := prod_nonneg fun _ _ => by positivity
  exact ⟨show c + (k+1) ≤ 55 by omega, strict,
    (mul_le_mul_of_nonneg_left floor nn).trans upper⟩

#print axioms zzp_filter
#print axioms zzp_table
#print axioms zzp_sorted
#print axioms zzp_catalogue
#print axioms zzp_tests

end FiveSeedForest
