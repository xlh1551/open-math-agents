import ConeflowerRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q r : ℕ} {S : Finset ℕ} {a : Bool}

/-- Small ordinary outside vertices. In the exceptional case the pair
31 and 61 will be paid exactly, separately from this forest. -/
noncomputable def cnfW (n : ℕ) (S : Finset ℕ) (a : Bool) :=
  (crdOutside n S \ S).filter fun q => q < 2^21 ∧ (a = true → q ≠ 31 ∧ q ≠ 61)

theorem cnf_mem (h : q ∈ cnfW n S a) :
    q ∈ crdOutside n S ∧ q ∉ S ∧ q < 2^21 ∧ (a = true → q ≠ 31 ∧ q ≠ 61) := by
  obtain ⟨m, rest⟩ := mem_filter.mp h
  exact ⟨(mem_sdiff.mp m).1, (mem_sdiff.mp m).2, rest⟩

theorem cnf_disjoint (n : ℕ) (S : Finset ℕ) (a : Bool) :
    Disjoint (anchorForest n S) (cnfW n S a) := by
  apply disjoint_left.mpr
  intro q qm h
  exact (mem_sdiff.mp (cnf_mem h).1).2 (mem_insert_of_mem (mem_of_mem_erase qm))

theorem cnf_sub (D : Data n S) (a : Bool) : cnfW n S a ⊆ (ordinary n S).erase 3 := by
  intro q h
  obtain ⟨qm, out, _⟩ := cnf_mem h
  have res := (crl_plain D qm out).2.2
  exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨(mem_sdiff.mp qm).1, by omega, out⟩⟩

theorem cnf_closed (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2) :
    chrClosed n S (cnfW n S a) := by
  refine ⟨cnf_sub D a, ?_⟩
  intro q h p pm dv
  obtain ⟨qm, out, lt, skip⟩ := cnf_mem h
  obtain ⟨pn, ne, away⟩ := mem_filter.mp (mem_of_mem_erase pm)
  have pr := Nat.prime_of_mem_primeFactors pn
  have hit : p ∣ crdPower n q+1 := by rwa [(crl_plain D qm out).1]
  have po := ctn_force D pr ne qm hit
  have small : p < 2^21 := by
    have le := Nat.le_of_dvd (Nat.succ_pos q) dv
    have res := (ced_spec D pm).2
    omega
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨po, away⟩, small, ?_⟩
  intro on
  have here : q ∈ clvV n S a := by
    refine mem_sdiff.mpr ⟨cnf_sub D a h, ?_⟩
    rw [clvDrop, if_pos on]
    simp only [mem_insert, mem_singleton, not_or]
    exact skip on
  have child := (clv_closed D ha).2 q here p pm dv
  have miss := (mem_sdiff.mp child).2
  rw [clvDrop, if_pos on] at miss
  simpa only [mem_insert, mem_singleton, not_or] using miss

/-- When the exponent of 11 is two, the free terminal 31 is paid
separately and is absent from both sides of the terminal comparison. -/
theorem cnf_omit31 (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2)
    (on : a = true) : 31 ∉ anchorForest n S ∪ cnfW n S a := by
  intro h
  rcases mem_union.mp h with left|right
  · have out := (ctn_chain D (by rw [ha.mp on]; decide)).2.2.1
    exact (mem_sdiff.mp out).2 (mem_insert_of_mem (mem_of_mem_erase left))
  exact ((cnf_mem right).2.2.2 on).1 rfl

theorem cnf_omit11 (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (on : a = true)
    (h : q ∈ anchorForest n S ∪ cnfW n S a) : q ≠ 241 ∧ q ≠ 967 := by
  have qm : q ∈ clvU n S := (mem_union.mp h).elim (fun m => ced_anchor n S m)
    (fun m => cnf_sub D a m)
  constructor
  · rintro rfl
    exact clv_eleven D large (ha.mp on) qm (by decide) (by decide)
  rintro rfl
  exact clv_eleven D large (ha.mp on) qm (by decide) (by decide)

#print axioms cnf_mem
#print axioms cnf_disjoint
#print axioms cnf_sub
#print axioms cnf_closed
#print axioms cnf_omit31
#print axioms cnf_omit11

end FiveSeedForest
