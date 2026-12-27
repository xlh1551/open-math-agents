import ColumbineComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S : Finset ℕ} {a : Bool}

noncomputable def cmfPaid (n : ℕ) (S : Finset ℕ) (a : Bool) :=
  (arn_terminals (colW n S a)).filter fun q => ∃ s ∈ S, s ∣ q+1

noncomputable def cmfFree (n : ℕ) (S : Finset ℕ) (a : Bool) :=
  (arn_terminals (colW n S a)).filter fun q => ¬ ∃ s ∈ S, s ∣ q+1

noncomputable def cmfLeaves (n : ℕ) (S : Finset ℕ) (a : Bool) :=
  cedFree n S ∪ cmfFree n S a

theorem cmf_right (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2)
    (h : q ∈ cmfPaid n S a) : cisEligible S q :=
  cis_eligible D (col_closed D ha) (mem_filter.mp h).1 (mem_filter.mp h).2

theorem cmf_paid_disjoint (n : ℕ) (S : Finset ℕ) (a : Bool) :
    Disjoint (cedPaid n S) (cmfPaid n S a) := by
  apply disjoint_left.mpr
  intro q left right
  exact disjoint_left.mp (col_disjoint n S a) (ctr_member left)
    (mem_filter.mp (mem_filter.mp right).1).1

theorem cmf_free_disjoint (n : ℕ) (S : Finset ℕ) (a : Bool) :
    Disjoint (cedFree n S) (cmfFree n S a) := by
  apply disjoint_left.mpr
  intro q left right
  exact disjoint_left.mp (col_disjoint n S a) (mem_filter.mp (mem_filter.mp left).1).1
    (mem_filter.mp (mem_filter.mp right).1).1

theorem cmf_form (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2)
    (h : q ∈ cmfLeaves n S a) :
    q.Prime ∧ ∃ v : ℕ, Odd v ∧ q+1 = 2^v := by
  rcases mem_union.mp h with m|m
  · exact ced_form D m
  obtain ⟨leaf, free⟩ := mem_filter.mp m
  obtain ⟨pr, res⟩ := ced_spec D (col_sub D a (mem_filter.mp leaf).1)
  have supp := chr_support D (col_closed D ha) leaf
  have same : (q+1).primeFactors = {2} := by
    ext p
    constructor
    · intro pm
      rcases mem_insert.mp (supp pm) with eq|sm
      · exact mem_singleton.mpr eq
      exact (free ⟨p, sm, Nat.dvd_of_mem_primeFactors pm⟩).elim
    intro pm
    rw [mem_singleton.mp pm]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, Nat.succ_ne_zero q⟩
  let v := (q+1).factorization 2
  have form : q+1 = 2^v := by
    have eq := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)
    rwa [same, prod_singleton] at eq
  refine ⟨pr, v, ?_, form⟩
  apply Nat.odd_iff.mpr
  by_contra bad
  have even : v = 2*(v/2) := by omega
  have mod := (show Nat.ModEq 3 (2^2) 1 by decide).pow (v/2)
  rw [←pow_mul, ←even, one_pow, ←form] at mod
  change (q+1)%3 = 1 at mod
  omega

theorem cmf_miss (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2)
    (on : a = true) : 31 ∉ cmfLeaves n S a := by
  intro h
  apply col_omit31 D ha on
  rcases mem_union.mp h with left|right
  · exact mem_union.mpr (Or.inl (mem_filter.mp (mem_filter.mp left).1).1)
  exact mem_union.mpr (Or.inr (mem_filter.mp (mem_filter.mp right).1).1)

#print axioms cmf_right
#print axioms cmf_paid_disjoint
#print axioms cmf_free_disjoint
#print axioms cmf_form
#print axioms cmf_miss

end FiveSeedForest
