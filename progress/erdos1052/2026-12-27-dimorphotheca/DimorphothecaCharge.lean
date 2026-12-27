import DimorphothecaCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q s : ℕ} {S V T : Finset ℕ} {b : Bool}

theorem dml_sum (V : Finset ℕ) (s : ℕ) :
    charge V s = ∑ q ∈ V, (q+1).factorization s :=
  Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q)

theorem dml_mono (sub : V ⊆ T) (s : ℕ) : charge V s ≤ charge T s := by
  rw [dml_sum, dml_sum]
  exact sum_le_sum_of_subset sub

theorem dml_flags (b : Bool) : cytFlags b ⊆ ctoFiftyThree.toFinset := by
  cases b <;> decide +kernel

/-- On the full list of small paid terminals the three-place debit, with
the renaming turned off, equals the entire valuation at each label. -/
theorem dml_exact (D : Data n S) (shape : S = crlLabels 53) (sub : V ⊆ ctoFiftyThree.toFinset)
    (sm : s ∈ S) : cypDebit false V s = charge V s := by
  have cert : ∀ p ∈ ctoFiftyThree, ∀ r ∈ crlLabels 53,
      ¬ r^(cruMult false p r + 1) ∣ p+1 := by decide +kernel
  rw [cypDebit, dml_sum]
  apply sum_congr rfl
  intro q qm
  have pr := ((D.repeated s).mp sm).1
  have le {k : ℕ} : s^k ∣ q+1 ↔ k ≤ (q+1).factorization s :=
    pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)
  have lo := crc_power false q s
  rw [show cwlKey false q = q by simp [cwlKey]] at lo
  apply Nat.le_antisymm (le.mp lo)
  exact Nat.le_of_not_gt fun gt =>
    cert q (List.mem_toFinset.mp (sub qm)) s (shape ▸ sm) (le.mpr gt)

theorem dml_identity (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (qm : q ∈ clvU n S) : cwlKey b q = q := by
  by_cases hit : b = true ∧ cwlKey b q = 373
  · obtain ⟨on, eq⟩ := hit
    subst b
    have member := dml_mem D large cost hb
    have same := cwl_inj D large (cyt_cases D large cost hb).2 qm member
      (eq.trans (by decide : 373 = cwlKey true 373))
    exact eq.trans same.symm
  exact crc_same hit

theorem dml_keys (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    cypKeys n S b = cedPaid n S := by
  have same (q : ℕ) (h : q ∈ cedPaid n S) :=
    dml_identity D large cost hb (ced_anchor n S (ctr_member h))
  ext q
  constructor
  · intro h
    obtain ⟨p, pm, rfl⟩ := mem_image.mp h
    rwa [same p pm]
  intro h
  exact mem_image.mpr ⟨q, h, same q h⟩

/-- The only two ordinary shifts divisible by eleven in the low case are
44 and 374. They are binary paid terminals whenever they belong to T. -/
theorem dml_visit (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : true = true ↔ ¬4 ∣ n.factorization 11)
    (qm : q ∈ sourceForest n S 2) (dv : 11 ∣ q+1) :
    (q = 43 ∨ q = 373) ∧ q ∈ cypKeys n S true ∩ cytFlags true := by
  have ne : q ≠ 3 := by rintro rfl; exact (by decide : ¬11 ∣ 3+1) dv
  have am : q ∈ anchorForest n S := mem_erase.mpr ⟨ne, qm⟩
  have kind : q = 43 ∨ q = 373 := by
    by_cases eq : q = 43
    · exact Or.inl eq
    have test : cwlKey true q = 373 := if_pos ⟨rfl,eq,dv⟩
    exact Or.inr ((dml_identity D large cost hb (ced_anchor n S am)).symm.trans test)
  have mem : q ∈ cytFlags true := by rcases kind with rfl|rfl <;> decide +kernel
  rw [dml_keys D large cost hb]
  have sm : 11 ∈ S := by rw [(cyt_cases D large cost hb).1]; decide
  refine ⟨kind, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨am, ?_⟩, ⟨11,sm,dv⟩⟩, mem⟩⟩
  intro p pm div
  obtain ⟨pr, mod⟩ := ced_spec D (ced_anchor n S pm)
  have small := Nat.le_of_dvd (Nat.succ_pos q) div
  have cert : ∀ p ∈ range 375, 1 < p → p % 6 = 1 → p ≠ 187 → ¬p ∣ 44 ∧ ¬p ∣ 374 := by decide +kernel
  have no := cert p (mem_range.mpr (by omega)) pr.one_lt mod
    (fun eq => (by decide : ¬Nat.Prime 187) (eq ▸ pr))
  rcases kind with rfl|rfl
  · exact no.1 div
  exact no.2 div

theorem dml_charge (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let E := cypKeys n S b ∩ cytFlags b
    (∀ s ∈ S, charge E s ≤ charge T s) ∧ (b = true → charge E 11 = charge T 11) := by
  intro T E
  have sub : E ⊆ T := by
    unfold E
    rw [dml_keys D large cost hb]
    exact fun _ qm => mem_of_mem_erase (ctr_member (mem_inter.mp qm).1)
  refine ⟨fun s _ => dml_mono sub s, ?_⟩
  intro on
  rw [dml_sum, dml_sum]
  apply sum_subset sub
  intro q qm miss
  apply Nat.factorization_eq_zero_of_not_dvd
  intro dv
  unfold E at miss
  rw [on] at miss
  exact miss (dml_visit D large cost (on ▸ hb) qm dv).2

theorem dml_eleven (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : true = true ↔ ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let E := cypKeys n S true ∩ cytFlags true
    charge T 11 = (if 43 ∈ E then 1 else 0) + (if 373 ∈ E then 1 else 0) := by
  intro T E
  have shape := (cyt_cases D large cost hb).1
  have sub : E ⊆ ctoFiftyThree.toFinset := inter_subset_right.trans (dml_flags true)
  have sm : 11 ∈ S := by rw [shape]; decide
  rw [←(dml_charge D large cost hb).2 rfl, ←dml_exact D shape sub sm, cypDebit]
  calc
    _ = ∑ q ∈ E, ((if q = 43 then 1 else 0) + (if q = 373 then 1 else 0)) := by
      apply sum_congr rfl
      intro q qm
      have inside : q ∈ T := by
        have h := (mem_inter.mp qm).1
        rw [dml_keys D large cost hb] at h
        exact mem_of_mem_erase (ctr_member h)
      by_cases dv : 11 ∣ q+1
      · rcases (dml_visit D large cost hb inside dv).1 with rfl|rfl <;> decide
      have cert : ∀ p ∈ ctoFiftyThree, ¬11 ∣ p+1 →
          cruMult false p 11 = (if p = 43 then 1 else 0) + (if p = 373 then 1 else 0) := by
        decide +kernel
      exact cert q (List.mem_toFinset.mp (sub qm)) dv
    _ = _ := by rw [sum_add_distrib]; simp

#print axioms dml_sum
#print axioms dml_mono
#print axioms dml_flags
#print axioms dml_exact
#print axioms dml_identity
#print axioms dml_keys
#print axioms dml_visit
#print axioms dml_charge
#print axioms dml_eleven

end FiveSeedForest
