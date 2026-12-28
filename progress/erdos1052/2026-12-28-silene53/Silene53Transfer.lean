import Senna53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 6200

variable {n p : ℕ} {S : Finset ℕ} {A : List ℕ} {M : List (List ℕ)}

/-- The earlier catalogue only needs the two exclusions, independently
of the cost used to derive them. -/
theorem sli_key (D : Data n S) (shape : S = crlLabels 53)
    (ha : false = true ↔ n.factorization 11 = 2)
    (hb : false = true ↔ ¬4 ∣ n.factorization 11)
    (avoid : 7 ∈ A ∧ 31 ∈ A) (dis : Disjoint A.toFinset (kdnOutside n S false))
    (pm : p ∈ kdnOutside n S false) (small : p < 58000) : p ∈ myxKeys := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨pr, mod⟩ := ced_spec D (lvd_sub D false pm)
    have miss : p ∉ A := fun m => disjoint_left.mp dis (List.mem_toFinset.mpr m) pm
    have seven : p ≠ 7 := fun e => miss (e.symm ▸ avoid.1)
    have thirty : p ≠ 31 := fun e => miss (e.symm ▸ avoid.2)
    exact myx_table pr small mod seven thirty (myx_shift D shape ha hb pm small
      (fun q lt qm => ih q lt qm (lt.trans small)))

theorem sli_full (D : Data n S) (shape : S = crlLabels 53)
    (ha : false = true ↔ n.factorization 11 = 2)
    (hb : false = true ↔ ¬4 ∣ n.factorization 11)
    (avoid : 7 ∈ A ∧ 31 ∈ A) (dis : Disjoint A.toFinset (kdnOutside n S false)) :
    myxCover (nrxPrefix (kdnOutside n S false) 58000) myxUniverse := by
  intro q qm
  obtain ⟨member, small⟩ := mem_filter.mp qm
  have mem := sli_key D shape ha hb avoid dis member small
  obtain ⟨⟨s,c,L⟩, row, eq⟩ := List.mem_map.mp mem
  change s = q at eq
  subst s
  obtain ⟨cost, all⟩ := myx_item D shape ha hb member row
  refine ⟨L, by rwa [cost], ?_⟩
  intro r rm
  obtain ⟨m, lt, dv⟩ := all r rm
  exact ⟨mem_filter.mpr ⟨m, lt.trans small⟩, lt, dv⟩

abbrev SliEntry := ChvVector × List (List ℕ)

abbrev sliReady (z : SliEntry) : Prop :=
  16 ≤ fmtBits z.1 ∧ fmtBits z.1 ≤ 66 ∧
    (∀ B ∈ z.2, 7 ∈ B ∧ 31 ∈ B) ∧ nmxCheck false z.2 = true

/-- Reuse the prefix proof with any suitable high-branch mask family.
The bound on the dyadic index restores the eleven large slots. -/
theorem sli_transfer (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2)
    (pick : A ∈ M) (dis : Disjoint A.toFinset (kdnOutside n S false))
    (ready : sliReady (chvVector (sourceForest n S 2) 53,M)) (finish : NglFinish) :
    let h := chvVector (sourceForest n S 2) 53
    nglCheck (olvWrap false h finish) false h M = true → olvReached finish false n S 22000 := by
  intro h test
  let O := kdnOutside n S false
  let R := nmxCatalogue false M
  let W := nrxRows 22000 R
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [ne]
  have small := cost.le.trans (by decide : 13 ≤ 22)
  have hb := kdn_branch D large shape small ha
  obtain ⟨base, cap, masks, check⟩ := ready
  have bound : kdnM n S ≤ 66 := by
    rw [←(mlw_index D shape).2.1]
    exact cap
  have many := kdn_reserve (k := 10) (t := 28) D large shape small ha bound
    (by decide) (by unfold kdnFits; decide +kernel)
  have cut : 22000 ≤ 58000 := by decide
  have tests : nrxTests false h 22000 (nrxPrefix O 22000) :=
    nrx_bound D large shape ha hb (filter_subset _ _) (nrx_lower _ _) (nrx_large cut many)
  have checks : myxFilter false M R ∧ nmxTable 22000 W (nmxBuild 22000 W) = true := by
    simpa only [nmxCheck, Bool.and_eq_true, decide_eq_true_eq] using check
  have full := sli_full D shape ha hb (masks A pick) dis
  have filtered : myxCover (nrxPrefix O 58000) R :=
    myx_filter full pick (dis.mono_right (filter_subset _ _))
      (fun _ _ on => (Bool.false_ne_true on).elim) checks.1
  have sep : nerSep O := fun _ pm _ sm _ qm => lvd_unique D pm sm qm
  have ok : nerPossible false h 22000 O A W (nrxSlots false (fmtBits h)) 1 ∅ :=
    ner_start ⟨sep,dis,tests,base,cap⟩ (nrx_cover cut filtered) (nrx_sorted 22000 checks.1.1)
  exact olv_reached D large shape ha hb finish
    (ngl_start (finish := olvWrap false h finish) pick checks.2 ok test)

theorem sli_reject {more : ℕ → Bool} {f : ℕ} (D : Data n S)
    (large : 17 ≤ padicValNat 2 n) (cost : oddCost S (sourceForest n S 2) = 13)
    (ne : n.factorization 11 ≠ 2) (pick : A ∈ M)
    (dis : Disjoint A.toFinset (kdnOutside n S false))
    (ready : sliReady (chvVector (sourceForest n S 2) 53,M))
    (pass : paePass more)
    (test : paeCheck more f false (chvVector (sourceForest n S 2) 53) M = true) : False := by
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [ne]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  obtain ⟨j,u,v,J,r,rep,tail,ok⟩ := sli_transfer D large cost ne pick dis ready
    (paeRun false more f 22000) test
  exact pae_sound D large shape ha hb pass f (by decide : 373 < 22000) ⟨r,tail,rep⟩ ok

#print axioms sli_key
#print axioms sli_full
#print axioms sli_transfer
#print axioms sli_reject

end FiveSeedForest
