import CinerariaRoot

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
noncomputable def cinW (n : ℕ) (S : Finset ℕ) (a : Bool) :=
  (crdOutside n S \ S).filter fun q => q < 2^32 ∧ (a = true → q ≠ 31 ∧ q ≠ 61)

theorem cin_mem (h : q ∈ cinW n S a) :
    q ∈ crdOutside n S ∧ q ∉ S ∧ q < 2^32 ∧ (a = true → q ≠ 31 ∧ q ≠ 61) := by
  obtain ⟨m, rest⟩ := mem_filter.mp h
  exact ⟨(mem_sdiff.mp m).1, (mem_sdiff.mp m).2, rest⟩

theorem cin_disjoint (n : ℕ) (S : Finset ℕ) (a : Bool) :
    Disjoint (anchorForest n S) (cinW n S a) := by
  apply disjoint_left.mpr
  intro q qm h
  exact (mem_sdiff.mp (cin_mem h).1).2 (mem_insert_of_mem (mem_of_mem_erase qm))

theorem cin_parent (D : Data n S) (pm : p ∈ (ordinary n S).erase 3)
    (qm : q ∈ crdOutside n S) (rm : r ∈ crdOutside n S)
    (first : p ∣ crdPower n q+1) (second : p ∣ crdPower n r+1) : q = r := by
  obtain ⟨pn, ne, out⟩ := mem_filter.mp (mem_of_mem_erase pm)
  by_contra diff
  apply separated D (mem_sdiff.mp qm).1 (mem_sdiff.mp rm).1 diff
    (Nat.prime_of_mem_primeFactors pn) ne out
  · rwa [Nat.add_comm 1]
  rwa [Nat.add_comm 1]

theorem cin_sub (D : Data n S) (a : Bool) : cinW n S a ⊆ (ordinary n S).erase 3 := by
  intro q h
  obtain ⟨qm, out, _⟩ := cin_mem h
  have res := (crl_plain D qm out).2.2
  exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨(mem_sdiff.mp qm).1, by omega, out⟩⟩

theorem cin_closed (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    chrClosed n S (cinW n S a) := by
  refine ⟨cin_sub D a, ?_⟩
  intro q h p pm dv
  obtain ⟨qm, out, lt, skip⟩ := cin_mem h
  obtain ⟨pn, ne, away⟩ := mem_filter.mp (mem_of_mem_erase pm)
  have pr := Nat.prime_of_mem_primeFactors pn
  have hit : p ∣ crdPower n q+1 := by rwa [(crl_plain D qm out).1]
  have po := ctn_force D pr ne qm hit
  have small : p < 2^32 := by
    have le := Nat.le_of_dvd (Nat.succ_pos q) dv
    have res := (ced_spec D pm).2
    omega
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨po, away⟩, small, ?_⟩
  intro on
  obtain ⟨m11, m61, _, x61, _⟩ := ctn_chain D (ha.mp on)
  have s11 : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  constructor
  · rintro rfl
    exact (skip on).2 (cin_parent D pm qm m61 hit (by rw [x61]; decide))
  rintro rfl
  have div : 61 ∣ crdPower n 11+1 := by
    by_contra miss
    exact ha.mp on (cst_lift (cst_even D s11) (by decide : 61 ∣ 11^2+1) miss)
  exact out ((cin_parent D pm qm m11 hit div).symm ▸ s11)

theorem cin_seven (D : Data n S) (a : Bool) (bad : ¬8 ∣ n.factorization 17) :
    7 ∈ arn_terminals (cinW n S a) := by
  have mem := (chc_chain D bad).2.1
  have out : 7 ∉ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem, out⟩, by decide,
    fun _ => by decide⟩, ?_⟩
  intro p pm dv
  have pr := (ced_spec D (cin_sub D a pm)).1
  have ne := (mem_filter.mp (mem_of_mem_erase (cin_sub D a pm))).2.1
  exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
    (pr.dvd_of_dvd_pow (show p ∣ 2^3 from dv)))

#print axioms cin_mem
#print axioms cin_disjoint
#print axioms cin_parent
#print axioms cin_sub
#print axioms cin_closed
#print axioms cin_seven

end FiveSeedForest
