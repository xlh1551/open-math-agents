import FiveNoFiveBinaryBillionCounts
namespace FiveNoFive
open Finset

noncomputable def topLayer (d : ℕ) : Finset ℕ :=
  (2^d+1).primeFactors.filter (fun q => orderOf (-2:ZMod q)=d)

private theorem lower_divisor {r d : ℕ} (dp : 0<d) (rd : r∣d) (ne : r≠d) :
    ∃p∈d.primeFactors, r∣d/p := by
  obtain ⟨c,e⟩ := rd
  have nc : c≠1 := by rintro rfl; simp_all
  obtain ⟨p,pp,pc⟩ := Nat.exists_prime_and_dvd nc
  obtain ⟨k,ck⟩ := pc
  have form : d=(r*k)*p := by rw [e,ck];ring
  have pd : p∣d := form ▸ dvd_mul_left p _
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨pp,pd,dp.ne'⟩, by rw [form,Nat.mul_div_cancel _ pp.pos];exact dvd_mul_right ..⟩

private theorem shift_of_neg_order {q e : ℕ} (odd : Odd e) (dv : orderOf (-2:ZMod q)∣e) :
    q∣2^e+1 := by
  have z := orderOf_dvd_iff_pow_eq_one.mp dv
  rw [odd.neg_pow] at z
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -z

theorem shift_covered_by_lower {d : ℕ} (od : Odd d) (sq : Squarefree (2^d+1)) :
    2^d+1 ≤ ((∏q∈topLayer d,q) * (∏p∈d.primeFactors,(2^(d/p)+1))) := by
  let rhs := (∏q∈topLayer d,q) * (∏p∈d.primeFactors,(2^(d/p)+1))
  have pos : 0<rhs := by
    apply Nat.mul_pos
    · exact Finset.prod_pos (fun q qm => (Nat.prime_of_mem_primeFactors (mem_filter.mp qm).1).pos)
    · exact Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  apply Nat.le_of_dvd pos
  rw [←Nat.prod_primeFactors_of_squarefree sq]
  apply (Nat.prod_primeFactors_dvd_iff pos.ne').mpr
  intro q qm
  have qp := Nat.prime_of_mem_primeFactors qm
  apply Nat.mem_primeFactors.mpr
  refine ⟨qp,?_,pos.ne'⟩
  by_cases highest : orderOf (-2:ZMod q)=d
  · exact (dvd_prod_of_mem (fun x : ℕ => x) (mem_filter.mpr ⟨qm,highest⟩ : q∈topLayer d)).trans (dvd_mul_right ..)
  · have dp : 0<d := by obtain ⟨t,ht⟩ := od;omega
    obtain ⟨p,pm,lower⟩ := lower_divisor dp (index_order od (Nat.dvd_of_mem_primeFactors qm)) highest
    have odd := od.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors pm))
    exact (shift_of_neg_order odd lower).trans ((dvd_prod_of_mem (fun z => 2^(d/z)+1) pm).trans (dvd_mul_left ..))

theorem unsigned_top_order {q d : ℕ} (qp : q.Prime) (qn : q≠2) (od : Odd d)
    (eq : orderOf (-2:ZMod q)=d) : orderOf (2:ZMod q)=2*d := by
  let _ : Fact q.Prime := ⟨qp⟩
  have first : orderOf (-1:ZMod q)=2 := by rw [orderOf_neg_one,ringChar.eq (ZMod q) q,if_neg qn]
  have co : (orderOf (-1:ZMod q)).Coprime (orderOf (-2:ZMod q)) := by
    rw [first,eq]
    exact Nat.coprime_two_left.mpr od
  simpa only [neg_mul_neg,one_mul,first,eq] using
    (Commute.all (-1:ZMod q) (-2)).orderOf_mul_eq_mul_orderOf_of_coprime co

end FiveNoFive
#print axioms FiveNoFive.shift_covered_by_lower
#print axioms FiveNoFive.unsigned_top_order
