import Statice53D

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem stx_root : stxPart [] = true :=
  (stx_join stx_bin_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stx_join stx_bin_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stx_join stx_bin_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stx_join stx_bin_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stx_join stx_bin_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stx_join stx_bin_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (stx_join stx_bin_1.2.2.1 (stx_join stx_bin_0.2.2.2.2.2.2.2.2.2.1 (stx_join stx_bin_0.2.2.2.2.2.2.2.2.2.2.1 (stx_join stx_bin_0.2.2.2.2.2.2.2.2.2.2.2.2.1 (stx_join (stx_join stx_bin_0.2.2.2.2.2.2.2.2.2.2.2.1 (stx_join stx_bin_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stx_join stx_bin_0.2.2.2.2.2.2.2.1 (stx_join (stx_join stx_bin_0.2.2.2.2.2.1 (stx_join stx_bin_0.2.2.2.2.1 (stx_join stx_bin_2.1 (stx_join stx_bin_0.2.2.1 (stx_join stx_bin_3 stx_bin_1.1))))) stx_bin_1.2.2.2.1)))) (stx_join (stx_join stx_bin_0.2.2.2.2.2.2.2.2.1 (stx_join stx_bin_0.2.2.2.2.2.2.1 (stx_join (stx_join stx_bin_0.2.2.2.1 (stx_join (stx_join stx_bin_2.2 (stx_join stx_bin_0.2.1 (stx_join stx_bin_1.2.1 stx_bin_0.1))) stx_bin_1.2.2.2.2.1)) stx_bin_1.2.2.2.2.2.1))) stx_bin_1.2.2.2.2.2.2))))))))))))

theorem stx_test74 : paeCheck paePlain 2 false stx74 sgoHigh74 = true := by
  have bridge {h : ChvVector} {M : List (List ℕ)}
      (P : List Bool → Bool) (f : NglFinish)
      (shape : P = pnxPart f false h M)
      (run : f = olvWrap false h (paeRun false paePlain 2 22000))
      (test : P [] = true) : paeCheck paePlain 2 false h M = true := by
    subst f
    subst P
    exact pnx_start test
  exact bridge (h := stx74) (M := sgoHigh74) stxPart stxFinish rfl rfl stx_root

variable {n : ℕ} {S : Finset ℕ}

theorem stx_pick {v : ChvVector} {M : List (List ℕ)}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2)
    (same : chvVector (sourceForest n S 2) 53 = v)
    (unique : ∀ z ∈ sgoHighGroups, z.1 = v → z.2 = M) :
    ∃ A ∈ M, Disjoint A.toFinset (kdnOutside n S false) := by
  obtain ⟨_, _, K, hit, A, pick, _, dis⟩ := sldx_high D large cost ne
  have eq : K = M := unique (chvVector (sourceForest n S 2) 53,K) hit same
  exact ⟨A, eq ▸ pick, dis⟩

theorem stx_unique74 : ∀ z ∈ sgoHighGroups, z.1 = stx74 → z.2 = sgoHigh74 := by
  decide +kernel

theorem stx_exclude74 (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2) :
    chvVector (sourceForest n S 2) 53 ≠ stx74 := by
  intro same
  obtain ⟨A, listed, dis⟩ := stx_pick D large cost ne same stx_unique74
  have ok := Eq.mpr (congrArg (fun v => sliReady (v,sgoHigh74)) same) stx_ready74
  have test := (congrArg (fun v => paeCheck paePlain 2 false v sgoHigh74) same).trans stx_test74
  exact sli_reject (A := A) (M := sgoHigh74) (more := paePlain) (f := 2)
    D large cost ne listed dis ok pae_plain test

theorem stx_small : ∀ t ∈ sprxPairs, t.1 ≠ stx74 → 2 ≤ t.1.2.1 ∧ t.2 ≤ 62 := by
  decide +kernel

/-- The first exclusion alone raises the second charge to at least two. -/
theorem stx_first (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (three : charge (sourceForest n S 2) 11 = 3) :
    2 ≤ charge (sourceForest n S 2) 17 ∧ kdnM n S ≤ 62 := by
  have branch := (sldx_three D large cost three).1
  have ne : n.factorization 11 ≠ 2 := fun e => (by decide : ¬4 ∣ 2) (e ▸ branch)
  exact stx_small _ (sprx_three D large cost three).1 (stx_exclude74 D large cost ne)

#print axioms stx_root
#print axioms stx_test74
#print axioms stx_pick
#print axioms stx_unique74
#print axioms stx_exclude74
#print axioms stx_small
#print axioms stx_first

end FiveSeedForest
