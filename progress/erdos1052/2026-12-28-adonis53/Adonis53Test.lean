import Adonis53Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- The extra prime would be p = 2b-1. First compare the normalized
balance modulo 1536. Only survivors need both ratio comparisons. -/
def adoCandidate (x y b : ℕ) : Bool :=
  let p := 2*b-1
  decide (¬Nat.ModEq 1536 (acrM*(y/2^33)*b) (x*p)) ||
    Bool.not (adoStrict x y p) || adoOver x y p

def adoExtra (j x y : ℕ) : Bool :=
  adoOver x y 58000 || (decide (j = 22) && adoOver x y (2^22) &&
    oxsGen (adoCandidate x y) 0 (2^21) 22 1 adoSupport)

def adoAt (j x y h : ℕ) : Bool :=
  decide (¬Nat.ModEq 3 (acrM*y*2^(5+h)) (2^60*x)) || adoCrude x y h ||
    decide (h = 21 ∧ ¬Nat.ModEq 1536 (acrM*(y/2^(55-j))) (2^(j-21)*x)) ||
    (decide (h = 22) && adoExtra j x y)

/-- h is the actual number of remaining ordinary primes. The budget j
can exceed h, so every h from 21 through j must be tested. -/
def adoFinish : NglFinish := fun j x y _ =>
  decide (2^(55-j) ∣ y) && (List.range (j-20)).all fun i => adoAt j x y (21+i)

variable {j h x y p b : ℕ} {J : List ℕ}

theorem ado_remain (test : adoFinish j x y J = true) (lo : 21 ≤ h) (hi : h ≤ j)
    (tri : Nat.ModEq 3 (acrM*y*2^(5+h)) (2^60*x)) (cheap : adoCrude x y h = false) :
    2^(55-j) ∣ y ∧
      ((h = 21 ∧ ¬Nat.ModEq 1536 (acrM*(y/2^(55-j))) (2^(j-21)*x)) ∨
       (h = 22 ∧ adoExtra j x y = true)) := by
  rw [adoFinish, Bool.and_eq_true] at test
  obtain ⟨dv, all⟩ := test
  have hit := List.all_eq_true.mp all (h-21) (List.mem_range.mpr (by omega))
  change adoAt j x y (21+(h-21)) = true at hit
  rw [show 21+(h-21) = h by omega] at hit
  refine ⟨of_decide_eq_true dv, ?_⟩
  simpa only [adoAt, decide_eq_false (not_not.mpr tri), cheap, Bool.false_or,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hit

theorem ado_extra (test : adoExtra j x y = true) (low : 58000 ≤ p)
    (bound : ∀ t ≤ p, adoOver x y t = false) :
    j = 22 ∧ p < 2^22 ∧ oxsGen (adoCandidate x y) 0 (2^21) 22 1 adoSupport = true := by
  rw [adoExtra, bound _ low, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at test
  refine ⟨test.1.1, ?_, test.2⟩
  exact lt_of_not_ge fun le => Bool.false_ne_true ((bound _ le).symm.trans test.1.2)

theorem ado_none (test : oxsGen (adoCandidate x y) 0 (2^21) 22 1 adoSupport = true)
    (small : p < 2^22) (eq : p+1 = 2*b) (cover : oxsCover b adoSupport)
    (res : Nat.ModEq 1536 (acrM*(y/2^33)*b) (x*p))
    (strict : adoStrict x y p = true) (over : adoOver x y p = false) : False := by
  have check := oxs_gen (f := 22) (x := 1) (lo := 0) (top := 2^21)
    ado_sorted cover (by omega) (by omega) (by omega) (by omega) test
  simp only [one_mul, adoCandidate, show 2*b-1 = p by omega, decide_eq_false (not_not.mpr res),
    strict, over, Bool.not_true, Bool.false_or, Bool.false_eq_true] at check

theorem ado_test : zzpRoot adoFinish (20+1) (2^24) = true := by
  decide +kernel

#print axioms ado_remain
#print axioms ado_extra
#print axioms ado_none
#print axioms ado_test

end FiveSeedForest
