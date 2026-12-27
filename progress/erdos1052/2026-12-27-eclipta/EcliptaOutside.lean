import EchinopsComplete
import EchinopsSuffix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q : ℕ} {S X V : Finset ℕ} {b : Bool}

abbrev EclRow := ℕ × ℕ × List ℕ

abbrev eclCover (X : Finset ℕ) (rows : List EclRow) : Prop :=
  ∀ p ∈ X, ∃ C, (p,branchCost p,C) ∈ rows ∧ ∀ q ∈ C, q ∈ X ∧ q < p ∧ q ∣ p+1

abbrev eclSep (X : Finset ℕ) : Prop :=
  ∀ p ∈ X, ∀ s ∈ X, ∀ q ∈ X, q ∣ p+1 → q ∣ s+1 → p = s

abbrev eclGood (b : Bool) (V X : Finset ℕ) : Prop :=
  ∀ p ∈ X, p.Prime ∧ p%6 = 1 ∧ p < 58000 ∧ p ∉ crlLabels 53 ∧
    p ∉ ({7,13,103,127,31,61} : Finset ℕ) ∧ p ∉ V ∧
    (b = true → 11 ∣ p+1 → p = 43 ∨ p = 373) ∧
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ crlLabels 53 → q ∣ p+1 →
      q ∈ X ∧ q < p ∧ ¬q^2 ∣ p+1

theorem ecl_sep (D : Data n S) (b : Bool) : eclSep (csmW n S b (deuBig n S)) := by
  intro p pm s sm q qm dp ds
  have sub := csm_sub D b (deuBig n S)
  obtain ⟨pn, q2, out⟩ := mem_filter.mp (mem_of_mem_erase (sub qm))
  have po := mem_of_mem_erase (sub pm)
  have so := mem_of_mem_erase (sub sm)
  by_contra ne
  exact separated D (mem_filter.mp po).1 (mem_filter.mp so).1 ne
    (Nat.prime_of_mem_primeFactors pn) q2 out (arn_shifted_dvd D po dp) (arn_shifted_dvd D so ds)

theorem ecl_limit (pm : p ∈ csmW n S b (deuBig n S)) : p < 58000 := by
  obtain ⟨po, out, small, _⟩ := csm_mem pm
  exact lt_of_not_ge fun h => small (mem_filter.mpr ⟨mem_sdiff.mpr ⟨po, out⟩, h⟩)

/-- The ordinary children remain outside after removing the large vertices.
The selected roots are all beyond the cutoff and closure holds before
restricting the remaining set to the initial interval. -/
theorem ecl_child (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (pm : p ∈ csmW n S b (deuBig n S)) (pr : q.Prime) (ne : q ≠ 2) (out : q ∉ S)
    (dv : q ∣ p+1) : q ∈ csmW n S b (deuBig n S) ∧ q < p ∧ ¬q^2 ∣ p+1 := by
  obtain ⟨L, roots, _⟩ := dia_table D large cost hb
  have closed := cyp_closed D hb roots.1
  have small := ecl_limit pm
  obtain ⟨po, away, _, skip⟩ := csm_mem pm
  have miss : p ∉ L := fun m => (not_le.mpr small) ((by decide : 58000 ≤ 90000).trans
    (roots.1.2 p m).2.2.1)
  have parent : p ∈ csmW n S b L :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨po, away⟩, miss⟩, skip⟩
  have child := chr_child D closed parent pr ne out dv
  obtain ⟨qo, _, _, kept⟩ := csm_mem child
  have step : q < p := by
    have up := Nat.le_of_dvd (Nat.succ_pos _) dv
    have mp := (crl_plain D po away).2.2
    have mq := (crl_plain D qo out).2.2
    have diff : q ≠ p := by
      rintro rfl
      exact pr.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp dv)
    omega
  have short : q ∉ deuBig n S := fun m => (not_le.mpr (step.trans small)) (mem_filter.mp m).2
  exact ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨qo, out⟩, short⟩, kept⟩,
    step, clv_once D closed parent child⟩

theorem ecl_good (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    eclGood b (cedPaid n S ∩ ctoFiftyThree.toFinset) (csmW n S b (deuBig n S)) := by
  intro p pm
  have shape := (cyt_cases D large cost hb).1
  obtain ⟨po, away, _, skip⟩ := csm_mem pm
  obtain ⟨_, pr, res⟩ := crl_plain D po away
  have no : p ∉ sourceForest n S 2 := fun h => (mem_sdiff.mp po).2 (mem_insert_of_mem h)
  refine ⟨pr, res, ecl_limit pm, by rwa [←shape], ?_,
    fun h => no (dpl_sub n S (mem_inter.mp h).1), ?_, ?_⟩
  · intro m
    obtain ⟨a, c⟩ := dia_chain D large cost hb
    have both : ({7,13,103,127,31,61} : Finset ℕ) =
        {7,13,103,127} ∪ ({31,61} : Finset ℕ) := by decide
    rw [both] at m
    have pair := (mem_union.mp m).resolve_left fun h => no (a h)
    cases b
    · exact no (c rfl pair)
    exact skip pair
  · intro on dv
    by_cases eq : p = 43
    · exact Or.inl eq
    have same := dml_identity D large cost hb (csm_sub D b (deuBig n S) pm)
    rw [cwlKey, if_pos ⟨on,eq,dv⟩] at same
    exact Or.inr same.symm
  intro q qp q2 out dv
  exact ecl_child D large cost hb pm qp q2 (by rwa [shape]) dv

#print axioms ecl_sep
#print axioms ecl_limit
#print axioms ecl_child
#print axioms ecl_good

end FiveSeedForest
