import Statice53Table

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ} {b : Bool} {A : List ℕ} {M : List (List ℕ)}

/-- This transfer works for either branch under the indicated dyadic
index bound. The prefix catalogue makes no assumption about 7 or 31. -/
theorem stx_reject {more : ℕ → Bool} {f : ℕ} (D : Data n S)
    (large : 17 ≤ padicValNat 2 n) (cost : oddCost S (sourceForest n S 2) = 13)
    (ha : b = true ↔ n.factorization 11 = 2) (pick : A ∈ M)
    (dis : Disjoint A.toFinset (kdnOutside n S b))
    (ready : stxReady b (chvVector (sourceForest n S 2) 53,M))
    (pass : paePass more)
    (test : stxCheck more f b (chvVector (sourceForest n S 2) 53) M = true) : False := by
  let h := chvVector (sourceForest n S 2) 53
  let O := kdnOutside n S b
  let R := stxCatalogue b M
  have shape := (scl_equality D large cost).1
  have small := cost.le.trans (by decide : 13 ≤ 22)
  have hb := kdn_branch D large shape small ha
  obtain ⟨base, cap, check⟩ := ready
  have bound : kdnM n S ≤ 66 := by
    rw [←(mlw_index D shape).2.1]
    exact cap
  have many := kdn_reserve (k := 10) (t := 28) D large shape small ha bound
    (by decide) (by unfold kdnFits; decide +kernel)
  have tests : nrxTests b h 22000 (nrxPrefix O 22000) :=
    nrx_bound D large shape ha hb (filter_subset _ _) (nrx_lower _ _)
      (nrx_large (by decide : 22000 ≤ 58000) many)
  have checks : stxFilter b M R ∧ nmxTable 22000 R (nmxBuild 22000 R) = true := by
    simpa only [stxValid, Bool.and_eq_true, decide_eq_true_eq] using check
  have low : ∀ p ∈ nrxPrefix O 22000, b = true → 11 ∣ p+1 → p = 43 ∨ p = 373 := by
    intro p pm on dv
    have member : p ∈ O := (mem_filter.mp pm).1
    exact lvd_hit D large (ha.mp on) (mem_of_mem_erase (lvd_sub D b member)) dv
  have full := stx_full D shape ha hb
  have filtered : myxCover (nrxPrefix O 22000) R :=
    stx_filter full pick (dis.mono_right (filter_subset _ _)) low checks.1
  have sep : nerSep O := fun _ pm _ sm _ qm => lvd_unique D pm sm qm
  have ok : nerPossible b h 22000 O A R (nrxSlots b (fmtBits h)) 1 ∅ :=
    ner_start ⟨sep,dis,tests,base,cap⟩ filtered checks.1.1
  have reached : olvReached (paeRun b more f 22000) b n S 22000 :=
    olv_reached D large shape ha hb (paeRun b more f 22000)
      (ngl_start (finish := olvWrap b h (paeRun b more f 22000)) pick checks.2 ok test)
  obtain ⟨j,u,v,J,r,rep,tail,success⟩ := reached
  exact pae_sound D large shape ha hb pass f (by decide : 373 < 22000)
    ⟨r,tail,rep⟩ success

#print axioms stx_reject

end FiveSeedForest
