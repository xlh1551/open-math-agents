import CinerariaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S W : Finset ℕ} {a : Bool}

/-- Local conditions for a terminal with at least one label from S. -/
def cisEligible (S : Finset ℕ) (q : ℕ) : Prop :=
  q.Prime ∧ q%6 = 1 ∧ (q+1).primeFactors ⊆ insert 2 S ∧ ∃ s ∈ S, s ∣ q+1

noncomputable def cisPaid (n : ℕ) (S : Finset ℕ) (a : Bool) :=
  (arn_terminals (cinW n S a)).filter fun q => ∃ s ∈ S, s ∣ q+1

noncomputable def cisFree (n : ℕ) (S : Finset ℕ) (a : Bool) :=
  (arn_terminals (cinW n S a)).filter fun q => ¬ ∃ s ∈ S, s ∣ q+1

noncomputable def cisLeaves (n : ℕ) (S : Finset ℕ) (a : Bool) :=
  cedFree n S ∪ cisFree n S a

theorem cis_eligible (D : Data n S) (C : chrClosed n S W)
    (leaf : q ∈ arn_terminals W) (paid : ∃ s ∈ S, s ∣ q+1) : cisEligible S q := by
  obtain ⟨pr, res⟩ := ced_spec D (C.1 (mem_filter.mp leaf).1)
  exact ⟨pr, res, chr_support D C leaf, paid⟩

theorem cis_left (D : Data n S) (h : q ∈ cedPaid n S) : cisEligible S q :=
  cis_eligible D (chr_anchor n S) (mem_filter.mp h).1 (mem_filter.mp h).2

theorem cis_right (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (h : q ∈ cisPaid n S a) : cisEligible S q :=
  cis_eligible D (cin_closed D ha) (mem_filter.mp h).1 (mem_filter.mp h).2

theorem cis_paid_disjoint (n : ℕ) (S : Finset ℕ) (a : Bool) :
    Disjoint (cedPaid n S) (cisPaid n S a) := by
  apply disjoint_left.mpr
  intro q left right
  exact disjoint_left.mp (cin_disjoint n S a) (ctr_member left)
    (mem_filter.mp (mem_filter.mp right).1).1

theorem cis_free_disjoint (n : ℕ) (S : Finset ℕ) (a : Bool) :
    Disjoint (cedFree n S) (cisFree n S a) := by
  apply disjoint_left.mpr
  intro q left right
  exact disjoint_left.mp (cin_disjoint n S a) (mem_filter.mp (mem_filter.mp left).1).1
    (mem_filter.mp (mem_filter.mp right).1).1

theorem cis_form (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (h : q ∈ cisLeaves n S a) :
    q.Prime ∧ ∃ v : ℕ, Odd v ∧ q+1 = 2^v := by
  rcases mem_union.mp h with m|m
  · exact ced_form D m
  obtain ⟨leaf, free⟩ := mem_filter.mp m
  obtain ⟨pr, res⟩ := ced_spec D (cin_sub D a (mem_filter.mp leaf).1)
  have supp := chr_support D (cin_closed D ha) leaf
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

theorem cis_miss (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (on : a = true) : 31 ∉ cisLeaves n S a := by
  intro h
  rcases mem_union.mp h with left|right
  · exact ced_miss left (ctn_chain D (ha.mp on)).2.2.1
  exact ((cin_mem (mem_filter.mp (mem_filter.mp right).1).1).2.2.2 on).1 rfl

#print axioms cis_eligible
#print axioms cis_left
#print axioms cis_right
#print axioms cis_paid_disjoint
#print axioms cis_free_disjoint
#print axioms cis_form
#print axioms cis_miss

end FiveSeedForest
