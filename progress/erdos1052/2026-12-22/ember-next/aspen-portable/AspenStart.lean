import AspenOrbit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}


theorem aspen_catalan (pp : p.Prime) (k : ℕ) :
    ∃j : ℕ,k≤j ∧ j≤2*k-1 ∧ ¬p∣alderCatalan j := by
  induction k with
  | zero => exact ⟨0,le_rfl,le_rfl,by rw [alderCatalan];exact pp.not_dvd_one⟩
  | succ k ih =>
    obtain ⟨m,km,up,good⟩ := ih
    by_cases lt : k<m
    · exact ⟨m,lt,by omega,good⟩
    by_contra! bad
    have dv := bad (2*m+1) (by omega) (by omega)
    have mid : m∈range (2*m+1) := mem_range.mpr (by omega)
    rw [alder_recur,←add_sum_erase _ _ mid,show 2*m-m=m by omega] at dv
    have rest : p∣∑i∈(range (2*m+1)).erase m,alderCatalan i*alderCatalan (2*m-i) := by
      apply Finset.dvd_sum
      intro i hi
      have ne := (mem_erase.mp hi).1
      have bound := mem_range.mp (mem_erase.mp hi).2
      rcases lt_or_gt_of_ne ne with h|h
      · exact dvd_mul_of_dvd_right (bad _ (by omega) (by omega)) _
      exact dvd_mul_of_dvd_left (bad _ (by omega) (by omega)) _
    exact (pp.dvd_mul.mp ((Nat.dvd_add_iff_left rest).mpr dv)).elim good good


theorem aspen_binomial (x n : ℕ) :
    ∃y : ℕ,2*(1+x)^(n+1)=2+2*(n+1)*x+(n+1)*n*x^2+x^3*y := by
  induction n with
  | zero => exact ⟨0,by ring⟩
  | succ n ih =>
    obtain ⟨y,eq⟩ := ih
    refine ⟨(n+1)*n+y*(1+x),?_⟩
    rw [pow_succ (1+x) (n+1),←mul_assoc,eq]
    ring

theorem aspen_rise (odd : Odd q) (big : 1<q) (start : 0<h)
    (base : 2^r=1+q^h*t) (nd : ¬q∣t) :
    ∃z : ℕ,¬q∣z ∧ 2^(r*q)=1+q^(h+1)*z := by
  obtain ⟨y,eq⟩ := aspen_binomial (q^h*t) (q-1)
  rw [Nat.sub_add_cancel (by omega : 1≤q),←base,←pow_mul] at eq
  have first : q^(h+2)∣q*(q-1)*(q^h*t)^2 := by
    rw [mul_pow,←pow_mul,show q*(q-1)*(q^(h*2)*t^2)=q^(h*2+1)*((q-1)*t^2) by rw [pow_succ];ring]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have second : q^(h+2)∣(q^h*t)^3*y := by
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  have dv : q^(h+2)∣2*(2^(r*q)) - 2*(1+q^(h+1)*t) := by
    rw [eq,show 2*(1+q^(h+1)*t)=2+2*q*(q^h*t) by rw [pow_succ];ring,add_assoc, Nat.add_sub_cancel_left]
    exact dvd_add first second
  have le : 1+q^(h+1)*t≤2^(r*q) := by
    rw [show q^(h+1)*t=q*(q^h*t) by rw [pow_succ];ring]
    rw [mul_assoc 2 q (q^h*t)] at eq
    omega
  rw [←Nat.mul_sub] at dv
  have cp := (Nat.coprime_two_right.mpr odd).pow_left (h+2)
  obtain ⟨z,hz⟩ := cp.dvd_of_dvd_mul_left dv
  have link := Nat.sub_add_cancel le
  rw [hz] at link
  refine ⟨t+q*z,?_,?_⟩
  · intro d
    exact nd ((Nat.dvd_add_iff_left (dvd_mul_right q z)).mpr d)
  rw [←link,show h+2=h+1+1 by omega,pow_succ q (h+1)]
  ring

#print axioms aspen_catalan
#print axioms aspen_binomial
#print axioms aspen_rise

end FiveSeedForest
