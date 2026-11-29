import FiveNoFiveCompleteSmallSources
import FiveBillionGrid

namespace FiveNoFive
open Finset

/-- The bottom dyadic layer has a prime above the cutoff if all its possible
small factors, taken once each, cannot cover its size. -/
theorem dyadic_large_factor {n z j T : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n)
    (zm : z∈S) (jpos : 0<j) (high : 2^j∣n.factorization z) (Tbound : T<2^30)
    (keep : List ℕ)
    (table : FiveBillion.Good z (3*2^(j+1)) keep 0 ((T-1)/(3*2^(j+1))+1))
    (nz : 0<2*keep.prod) (size : 2*keep.prod<z^(2^j)) :
    ∃q∈ordinary n S, T<q ∧ q∣1+z^n.factorization z := by
  let e := n.factorization z
  have zp := ((D.repeated z).mp zm).1
  have zm' := mem_of_repeated D zm
  have ep : 0<e := zp.factorization_pos_of_dvd D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors zm')
  let t := e.factorization 2
  let u := ordCompl[2] e
  have jt : j≤t := (Nat.prime_two.pow_dvd_iff_le_factorization ep.ne').mp high
  have ou : Odd u := Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two ep.ne' (even_iff_two_dvd.mp h))
  have split : e=2^t*u := (Nat.ordProj_mul_ordCompl_eq_self e 2).symm
  let Y := 1+z^(2^t)
  have yd : Y∣1+z^e := by
    rw [split,pow_mul]
    simpa only [Y,Nat.add_comm 1,one_pow] using ou.nat_add_dvd_pow_add_pow (z^(2^t)) 1
  have smallSq : Squarefree Y := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q qp qs
    by_cases q2 : q=2
    · subst q
      obtain ⟨s,st⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
      have mag := (ZMod.natCast_eq_zero_iff Y 4).mpr (show 4∣Y from qs)
      simp only [Y,st,pow_succ (2:ℕ),pow_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at mag
      exact (by decide : ∀v:ZMod 4, (1+v^2)≠0) _ mag
    have qd := (dvd_mul_right q q).trans (qs.trans yd)
    have ns := fun s => repeated_misses_support D (Or.inl h13) zm s qd
    have co := qp.coprime_iff_not_dvd.mpr (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))
    have nn := (co.mul_left co).dvd_of_dvd_mul_left (qs.trans (yd.trans (shift D zm')))
    exact ns ((D.repeated q).mpr ⟨qp,q2,by simpa only [pow_two] using nn⟩)
  by_contra! none
  have cap : Y.primeFactors⊆(2*keep.prod).primeFactors := by
    intro q qm
    obtain ⟨qp,qY,_⟩ := Nat.mem_primeFactors.mp qm
    apply Nat.mem_primeFactors.mpr
    refine ⟨qp,?_,nz.ne'⟩
    by_cases q2 : q=2
    · exact q2 ▸ dvd_mul_right _ _
    have hit := qY.trans yd
    have qn := to_n qp q2 (hit.trans (shift D zm'))
    have ns := fun s => repeated_misses_support D (Or.inl h13) zm s hit
    have mem := Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩
    have oq : q∈ordinary n S := mem_filter.mpr ⟨mem,q2,ns⟩
    have cut : q≤T := by by_contra! hi; exact none q oq hi hit
    have div := shift_order (j:=t) qp q2 (dvd_refl (2^t)) qY
    have jl : 2^(j+1)∣q-1 := (pow_dvd_pow 2 (by omega : j+1≤t+1)).trans div
    have four : 4∣q-1 := (show 2^2∣2^(j+1) from pow_dvd_pow 2 (by omega)).trans jl
    have q3 : q≠3 := by omega
    have no3 : ¬3∣q := fun h => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h).symm
    have m3 := D.simpleResidue q mem q2 (simple D qp q2 qn ns)
    have posQ := qp.two_le
    have m : 3∣q-1 := by omega
    have step := ((by decide : Nat.Coprime 3 2).pow_right (j+1)).mul_dvd_of_dvd_of_dvd m jl
    obtain ⟨k,ek⟩ := step
    have q0 := qp.pos
    have qeq : q=(3*2^(j+1))*k+1 := by omega
    have kbound : k<(T-1)/(3*2^(j+1))+1 := by
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (by positivity : 0<3*2^(j+1))).mpr
      rw [Nat.mul_comm,←ek]
      omega
    have short : t+1≤30 := by
      have lg := Nat.le_of_dvd (by have := qp.two_le; omega : 0<q-1) div
      by_contra! late
      have lb := Nat.pow_le_pow_right (by decide : 0<2) (show 30≤t+1 by omega)
      omega
    have cast := (ZMod.natCast_eq_zero_iff _ _).mpr qY
    simp only [Y,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at cast
    have neg : (z:ZMod q)^(2^t) = -1 := by linear_combination cast
    have root : (z:ZMod q)^(2^(t+1))=1 := by rw [pow_succ (2:ℕ),pow_mul,neg];norm_num
    have period := (orderOf_dvd_of_pow_eq_one root).trans (pow_dvd_pow 2 short)
    have proof := orderOf_dvd_iff_pow_eq_one.mp period
    have modQ := (ZMod.natCast_eq_natCast_iff' (z^(2^30)) 1 q).mp (by simpa only [Nat.cast_one,Nat.cast_pow] using proof)
    rw [Nat.mod_eq_of_lt qp.one_lt] at modQ
    have chk := table k (Nat.zero_le _) kbound
    simp only [FiveBillion.row,←qeq,FiveBillion.squares_eq,modQ,beq_self_eq_true,Bool.not_true,Bool.false_or] at chk
    have place := List.contains_iff_mem.mp chk
    exact (List.dvd_prod place).trans (dvd_mul_left _ _)
  have dv := (Nat.prod_primeFactors_dvd_iff nz.ne').mpr cap
  rw [Nat.prod_primeFactors_of_squarefree smallSq] at dv
  have height := Nat.le_of_dvd nz dv
  have pows := Nat.pow_le_pow_right zp.pos (Nat.pow_le_pow_right (by decide : 0<2) jt)
  change 1+z^(2^t)≤2*keep.prod at height
  omega

end FiveNoFive
#print axioms FiveNoFive.dyadic_large_factor
