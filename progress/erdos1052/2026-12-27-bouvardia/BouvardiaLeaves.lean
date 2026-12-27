import BouvardiaPrice

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b F q r z : ℕ} {S T : Finset ℕ}

theorem bov_weight (D : Data n S) (ro : r∈ordinary n S) (r3 : r≠3)
    (zm : z∈S) (dv : z∣r+1) :
    arn_weight r≤1/20 ∧ (z=17 → arn_weight r≤1/66) := by
  have rp := Nat.prime_of_mem_primeFactors (mem_filter.mp ro).1
  obtain ⟨zp,z2,_⟩ := (D.repeated z).mp zm
  have hit := (Nat.coprime_two_left.mpr (zp.odd_of_ne_two z2)).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (rp.odd_of_ne_two (mem_filter.mp ro).2.1).add_one) dv
  have big : 11≤z := by
    rcases D.shape with h|h <;> rw [h] at zm <;> simp only [mem_insert,mem_singleton] at zm <;> omega
  have le := Nat.le_of_dvd (Nat.succ_pos _) hit
  unfold arn_weight
  constructor
  · apply one_div_le_one_div_of_le (by norm_num)
    have : (21:ℚ)≤r := by exact_mod_cast (show 21≤r by omega)
    linarith
  intro eq
  rw [eq] at hit
  have mod := ordinary_mod_three D ro r3
  apply one_div_le_one_div_of_le (by norm_num)
  have : (67:ℚ)≤r := by exact_mod_cast (show 67≤r by omega)
  linarith

theorem bov_leaf (D : Data n S) (sub : T⊆ordinary n S)
    (no3 : 3∉T) (no7 : 7∉T) (no31 : 31∉T)
    (balance : F*shiftProduct T=2^(charge T 2)*z*(∏ q∈T,q))
    (zp : z.Prime) (m : q∈arn_terminals T) (miss : ¬z∣q+1) :
    ∃ v : ℕ,5<v ∧ Odd v ∧ q+1=2^v := by
  obtain ⟨qm,out⟩ := mem_filter.mp m
  have qo := sub qm
  have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp qo).1
  have no : q≠3 := fun e => no3 (e ▸ qm)
  have co : Nat.Coprime (q+1) (∏ s∈T,s) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro s sm
    have sp := Nat.prime_of_mem_primeFactors (mem_filter.mp (sub sm)).1
    exact (sp.coprime_iff_not_dvd.mpr (out s sm)).symm
  have hit : q+1∣F*shiftProduct T :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i : ℕ => i+1) qm) _
  rw [balance] at hit
  have power := (zp.coprime_iff_not_dvd.mpr miss).symm.dvd_of_dvd_mul_right
    (co.dvd_of_dvd_mul_right hit)
  obtain ⟨v,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp power
  have odd : Odd v := by
    apply Nat.odd_iff.mpr
    by_contra h
    have even : v=2*(v/2) := by omega
    have same := (show Nat.ModEq 3 (2^2) 1 by decide).pow (v/2)
    rw [←pow_mul,←even,one_pow,←eq] at same
    change (q+1)%3=1 at same
    have := ordinary_mod_three D qo no
    omega
  refine ⟨v,?_,odd,eq⟩
  have := Nat.odd_iff.mp odd
  have q7 : q≠7 := fun e => no7 (e ▸ qm)
  have q31 : q≠31 := fun e => no31 (e ▸ qm)
  have q2 := qp.two_le
  by_contra! small
  rcases (show v=1 ∨ v=3 ∨ v=5 by omega) with e|e|e <;> rw [e] at eq <;> omega

#print axioms bov_weight
#print axioms bov_leaf

end FiveSeedForest
