import UnitaryPoolActual
import UnitaryPoolSurvey
namespace UnitaryPool

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def oneException (n : ℕ) : Prop :=
  ∃ z : ℕ, ∀ p∈n.primeFactors, p≠2 → p≠z → p∈pool ∧ n.factorization p=1

private theorem unitary_from_product {n : ℕ} (hp : 0<n)
    (prod : (∏ p∈n.primeFactors,(1+p^n.factorization p))=2*n) : Erdos1052.IsUnitaryPerfect n := by
  have a := sum_udiv_eq_prod (n:=n) hp.ne'
  have b := sum_udiv_eq_sum_proper_add (n:=n) hp.ne'
  rw [prod] at a
  exact ⟨by omega,hp⟩

private theorem make_exception (n z : ℕ)
    (test : n.primeFactorsList.all (fun p => decide (p≠2 → p≠z → p∈pool ∧ n.factorization p=1))=true) :
    oneException n := by
  refine ⟨z,?_⟩
  intro p pm
  exact of_decide_eq_true (List.all_eq_true.mp test p (by simpa only [Nat.primeFactors, List.mem_toFinset] using pm))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem witnesses (n : ℕ) (mem : n ∈ [6,60,90,87360,146361946186458562560000]) :
    Erdos1052.IsUnitaryPerfect n ∧ oneException n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact ⟨unitary_from_product (by decide) (by decide +kernel),make_exception _ 3 (by decide +kernel)⟩
  · exact ⟨unitary_from_product (by decide) (by decide +kernel),make_exception _ 5 (by decide +kernel)⟩
  · exact ⟨unitary_from_product (by decide) (by decide +kernel),make_exception _ 3 (by decide +kernel)⟩
  · exact ⟨unitary_from_product (by decide) (by decide +kernel),make_exception _ 13 (by decide +kernel)⟩
  · exact ⟨unitary_from_product (by decide) (by decide +kernel),make_exception _ 5 (by decide +kernel)⟩

/-- If all but at most one odd prime divisor are simple and belong to the
eleven odd primes in Wall's number, the five known examples form the exact list. -/
theorem five_known_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ oneException n) ↔ n∈[6,60,90,87360,146361946186458562560000] := by
  constructor
  · rintro ⟨h,one⟩
    simpa only [knownValue,List.contains_iff_mem] using value_with_at_most_one_exception h all_subsets_checked one
  · exact witnesses n

end UnitaryPool
