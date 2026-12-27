import DigitalisLevels

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q r : ℕ} {S : Finset ℕ}

theorem euc_prime497221633 : Nat.Prime 497221633 := by
  apply FermatIndexClosure.prime_certificate (a := 5) (fuel := 29)
    (fs := [(2,16),(3,3),(281,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl <;> norm_num1

theorem euc_prime2752513 : Nat.Prime 2752513 := by
  apply FermatIndexClosure.prime_certificate (a := 20) (fuel := 22)
    (fs := [(2,17),(3,1),(7,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl <;> norm_num1

theorem euc_prime1376257 : Nat.Prime 1376257 := by
  apply FermatIndexClosure.prime_certificate (a := 5) (fuel := 21)
    (fs := [(2,16),(3,1),(7,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl <;> norm_num1

theorem euc_prime983826433 : Nat.Prime 983826433 := by
  apply FermatIndexClosure.prime_certificate (a := 11) (fuel := 30)
    (fs := [(2,18),(3,3),(139,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl <;> norm_num1

theorem euc_prime786433 : Nat.Prime 786433 := by
  apply FermatIndexClosure.prime_certificate (a := 10) (fuel := 20)
    (fs := [(2,18),(3,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl <;> norm_num1

/-- A forced ordinary shift has already used this occurrence of q. -/
theorem euc_used (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (pm : p ∈ crdOutside n S) (rm : r ∈ clvForced) (ne : p ≠ r)
    (qp : q.Prime) (two : q ≠ 2) (out : outside q) (hit : q ∣ r+1) :
    ¬q ∣ crdPower n p+1 := by
  intro dv
  have ro := mem_of_mem_erase (clv_forced D large rm)
  exact separated D (mem_sdiff.mp pm).1 (mem_filter.mp ro).1 ne qp two (outside_actual D out)
    (by rw [Nat.add_comm 1, ←crdPower]; exact dv) (arn_shifted_dvd D ro hit)

/-- Five further obstructions above the Digitalis level for 53.
The first and third use the forced shifts of 13 and 103 respectively. -/
theorem euc_level (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (sm : 53 ∈ S) : 262144 ∣ n.factorization 53 := by
  have first := crd_cover D sm
  have a : 16384 ∣ n.factorization 53 := by
    apply cst_lift (dgt_53 D large sm) (by decide +kernel : 497221633 ∣ 53^8192+1)
    intro hit
    obtain ⟨pm, eq⟩ := cne_jump D first euc_prime497221633 (by decide) hit
    exact euc_used D large pm (r := 13) (by decide) (by decide) (by norm_num : Nat.Prime 7)
      (by decide) (by decide) (by decide) (by rw [eq]; decide)
  have b : 32768 ∣ n.factorization 53 := cst_lift a (by decide +kernel : 65537 ∣ 53^16384+1)
    (cne_avoid D first (by decide) (by decide))
  have c : 65536 ∣ n.factorization 53 := by
    apply cst_lift b (by decide +kernel : 2752513 ∣ 53^32768+1)
    intro hit
    obtain ⟨pm, eq⟩ := cne_jump D first euc_prime2752513 (by decide) hit
    obtain ⟨rm, eqr⟩ := cne_jump D pm euc_prime1376257 (by decide) (by rw [eq]; decide)
    exact euc_used D large rm (r := 103) (by decide) (by decide) (by norm_num : Nat.Prime 13)
      (by decide) (by decide) (by decide) (by rw [eqr]; decide)
  have d : 131072 ∣ n.factorization 53 := by
    apply cst_lift c (by decide +kernel : 983826433 ∣ 53^65536+1)
    intro hit
    obtain ⟨pm, eq⟩ := cne_jump D first euc_prime983826433 (by decide) hit
    exact cne_avoid D pm (v := 173) (by decide) (by decide) (by rw [eq]; decide)
  apply cst_lift d (by decide +kernel : 786433 ∣ 53^131072+1)
  intro hit
  obtain ⟨pm, eq⟩ := cne_jump D first euc_prime786433 (by decide) hit
  exact cne_avoid D pm (v := 35747) (by decide) (by decide) (by rw [eq]; decide)

#print axioms euc_prime497221633
#print axioms euc_prime2752513
#print axioms euc_prime1376257
#print axioms euc_prime983826433
#print axioms euc_prime786433
#print axioms euc_used
#print axioms euc_level

end FiveSeedForest
