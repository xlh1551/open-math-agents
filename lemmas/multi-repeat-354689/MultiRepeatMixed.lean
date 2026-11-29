import MultiRepeatBinary
namespace MultiRepeat
open Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3)

private theorem cast_value {m b d : ℕ} (hb : 1<b) :
    (value b d : ZMod m)=(cyclotomic d (ZMod m)).eval (b:ZMod m) := by
  let X := (cyclotomic d ℤ).eval (b:ℤ)
  have pos : 0<X := cyclotomic_pos' d (by exact_mod_cast hb)
  have h := eval_intCast_map (Int.castRingHom (ZMod m)) (cyclotomic d ℤ) (b:ℤ)
  have eq : (X.natAbs:ℤ)=X := Int.natAbs_of_nonneg pos.le
  change (X.natAbs:ZMod m)=_
  rw [←Int.cast_natCast (R:=ZMod m),eq]
  simpa only [X,map_cyclotomic_int,Int.cast_natCast,Int.coe_castRingHom] using h.symm

theorem mixed_value_mod {b m q : ℕ} (hb : 4≤b)
    (qp : q.Prime) (q2 : q≠2) (four : 4∣m) (qm : q∣m) : value b m%3=1 := by
  obtain ⟨l,rfl⟩ := four
  have qh : q∣2*l := by
    rw [show 4*l=2*(2*l) by ring] at qm
    exact (qp.dvd_mul.mp qm).resolve_left (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))
  by_cases zero : l=0
  · subst l
    simp [value]
  have no {t : ℕ} (tp : t.Prime) (i : ℕ) : t^i≠2*l := by
    intro eq
    have div := dvd_mul_right 2 l
    rw [←eq] at div qh
    have t2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two tp).mp (Nat.prime_two.dvd_of_dvd_pow div)
    have tq := (Nat.prime_dvd_prime_iff_eq qp tp).mp (qp.dvd_of_dvd_pow qh)
    exact q2 (tq.trans t2.symm)
  have val := cast_value (m:=3) (d:=4*l) (by omega : 1<b)
  have poly := cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_mul_right 2 l) (ZMod 3)
  rw [show 4*l=(2*l)*2 by ring] at val ⊢
  rw [←poly,expand_eval] at val
  have squares : ∀ z : ZMod 3, z^2=0 ∨ z^2=1 := by decide
  rcases squares (b:ZMod 3) with sq|sq
  · rw [sq,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (by omega : 1<2*l)] at val
    exact (ZMod.natCast_eq_natCast_iff' _ 1 3).mp val
  · rw [sq,eval_one_cyclotomic_not_prime_pow (fun tp i => no tp i)] at val
    exact (ZMod.natCast_eq_natCast_iff' _ 1 3).mp val

/-- An already forced residue-two prime of order k creates a new residue-two
prime in each exact mixed order k*p^(j+1). No squarefree assumption. -/
theorem mixed_successor {b k p : ℕ} (hb : 4≤b) (kp : 0<k) (four : 4∣k)
    (pp : p.Prime) (p2 : p≠2) (p3 : p%3=2) (order : orderOf (b:ZMod p)=k) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r%3=2 ∧ p<r ∧ orderOf (b:ZMod r)=k*p^(j+1) ∧ k*p^(j+1)∣r-1 := by
  let D := k*p^(j+1)
  have dp : 0<D := Nat.mul_pos kp (pow_pos pp.pos _)
  have kd : k∣D := dvd_mul_right .. 
  have pd : p∣D := (dvd_pow_self p (Nat.succ_ne_zero j)).trans (dvd_mul_left ..)
  have fourD := four.trans kd
  have twoD := (by decide : 2∣4).trans fourD
  have pred := pred_multiple pp kp order
  have pk : ¬p∣k := by
    intro bad
    have := Nat.le_of_dvd (by have := pp.two_le;omega : 0<p-1) (bad.trans pred)
    omega
  let : Fact p.Prime := ⟨pp⟩
  let : NeZero (k:ZMod p) := ⟨fun eq => pk ((ZMod.natCast_eq_zero_iff _ _).mp eq)⟩
  have root : (cyclotomic (p^(j+1)*k) (ZMod p)).IsRoot (b:ZMod p) :=
    isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr (order ▸ IsPrimitiveRoot.orderOf _)
  have pval : p∣value b D := by
    rw [←ZMod.natCast_eq_zero_iff,cast_value (by omega)]
    simpa [D,Polynomial.IsRoot,Nat.mul_comm] using root
  have val := first_power hb pp dp fourD pd pval
  have mod3 := mixed_value_mod hb pp p2 fourD pd
  obtain ⟨z,eq⟩ := pval
  have zmod : z%3=2 := by rw [eq,Nat.mul_mod,p3] at mod3;omega
  obtain ⟨r,rp,rz,r3⟩ := exists_prime_mod3 z zmod
  have rv : r∣value b D := rz.trans (eq ▸ dvd_mul_left ..)
  have rn : r≠p := by
    rintro rfl
    have sq : r^2∣value b D := by rw [eq,pow_two];exact Nat.mul_dvd_mul_left r rz
    have nz : value b D≠0 := by omega
    have g := (pp.pow_dvd_iff_le_factorization nz).mp sq
    omega
  have rD : ¬r∣D := by
    intro div
    have pr := largest rp dp rv pp pd (Ne.symm rn)
    rcases rp.dvd_mul.mp div with rk|rr
    · have := Nat.le_of_dvd (by have := pp.two_le;omega : 0<p-1) (rk.trans pred)
      omega
    · exact rn ((Nat.prime_dvd_prime_iff_eq rp pp).mp (rp.dvd_of_dvd_pow rr))
  have ord := (period rp dp rv).trans ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd D rp).mpr (Or.inr rD))
  have con := pred_multiple rp dp ord
  have pr := Nat.le_of_dvd (by have := rp.two_le;omega : 0<r-1) (pd.trans con)
  exact ⟨r,rp,fun h => rD (h ▸ twoD),r3,by omega,ord,con⟩

#print axioms mixed_successor
end MultiRepeat
