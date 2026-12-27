import ElderberryTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q : ℕ} {S : Finset ℕ} {i a b : Bool}

theorem eld_full (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = crlLabels (if i then 41 else 53))
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (hit : p ∈ eldForcing i a b) : p ∈ arn_terminals (clvU n S) := by
  have C := (eld_split D hb).1
  obtain ⟨pm, leaf⟩ := mem_filter.mp (eld_forced D large e ha hb hit)
  exact mem_filter.mpr ⟨C.1 pm, fun q qm dv => leaf q (C.2 p pm q qm dv) dv⟩

theorem eld_support (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    ∃ i : Bool, S = crlLabels (if i then 41 else 53) ∧
      (n.factorization 11 = 2 → i = false) := by
  rcases D.shape with e|e
  · refine ⟨true, e, ?_⟩
    intro h
    have four := elc_four D large e
    rw [h] at four
    exact ((by decide : ¬4 ∣ 2) four).elim
  exact ⟨false, e, fun _ => rfl⟩

/-- All four remaining cases share these nine terminals. The terminal
31 is counted even when its ratio has already been removed. -/
theorem eld_common (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    ({7,31,37,43,67,127,151,157,271} : Finset ℕ) ⊆ arn_terminals (clvU n S) := by
  obtain ⟨i, e, _⟩ := eld_support D large
  let a := decide (n.factorization 11 = 2)
  let b := decide (¬4 ∣ n.factorization 11)
  have ha : a = true ↔ n.factorization 11 = 2 := decide_eq_true_iff
  have hb : b = true ↔ ¬4 ∣ n.factorization 11 := decide_eq_true_iff
  have all : ∀ p ∈ ({7,31,37,43,67,127,151,157,271} : Finset ℕ),
      p = 31 ∨ p ∈ eldForcing i a b := by
    cases i <;> cases a <;> cases b <;> decide +kernel
  intro p pm
  rcases all p pm with rfl|hit
  · exact clv_first D large (by decide)
  exact eld_full D large e ha hb hit

theorem eld_low (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (eq : n.factorization 11 = 2) : 373 ∈ arn_terminals (clvU n S) := by
  obtain ⟨i, e, _⟩ := eld_support D large
  have hb : true = true ↔ ¬4 ∣ n.factorization 11 := by rw [eq]; decide
  exact eld_full (a := true) D large e (iff_of_true rfl eq) hb (by cases i <;> decide +kernel)

/-- At exponent two, exactly the two indicated ordinary shifts consume
the entire supply of 11, even among shifts of prime powers. -/
theorem eld_exhausted (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (eq : n.factorization 11 = 2) (qm : q ∈ n.primeFactors)
    (dv : 11 ∣ 1+q^n.factorization q) : q = 43 ∨ q = 373 := by
  by_contra h
  obtain ⟨ne, away⟩ := not_or.mp h
  have x := mem_of_mem_erase (mem_filter.mp (clv_first D large (q := 43) (by decide))).1
  have y := mem_of_mem_erase (mem_filter.mp (eld_low D large eq)).1
  have sub : ({q,43,373} : Finset ℕ) ⊆ n.primeFactors :=
    insert_subset qm (insert_subset (mem_filter.mp x).1 (singleton_subset_iff.mpr (mem_filter.mp y).1))
  have prod : (∏ p ∈ n.primeFactors, (1 + p^n.factorization p)) = 2*n :=
    prod_eq_two_mul D.perfect
  have div := prod_dvd_prod_of_subset _ _ (fun p : ℕ => 1+p^n.factorization p) sub
  rw [prod, prod_insert (by simp [ne, away] : q ∉ ({43,373} : Finset ℕ)),
    prod_insert (by decide : 43 ∉ ({373} : Finset ℕ)), prod_singleton] at div
  have triple : 11^3 ∣ 2*n :=
    (mul_dvd_mul dv (mul_dvd_mul (arn_shifted_dvd D x (by decide : 11 ∣ 43+1))
      (arn_shifted_dvd D y (by decide : 11 ∣ 373+1)))).trans div
  have pow := (show Nat.Coprime (11^3) 2 by decide).dvd_of_dvd_mul_left triple
  have lo := ((show Nat.Prime 11 by norm_num).pow_dvd_iff_le_factorization D.perfect.2.ne').mp pow
  omega

theorem eld_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (eq : n.factorization 11 = 2) :
    ∀ q ∈ clvU n S, 11 ∣ q+1 → q = 43 ∨ q = 373 := by
  intro q qm dv
  have mem := mem_of_mem_erase qm
  exact eld_exhausted D large eq (mem_filter.mp mem).1 (arn_shifted_dvd D mem dv)

#print axioms eld_full
#print axioms eld_support
#print axioms eld_common
#print axioms eld_low
#print axioms eld_exhausted
#print axioms eld_complete

end FiveSeedForest
