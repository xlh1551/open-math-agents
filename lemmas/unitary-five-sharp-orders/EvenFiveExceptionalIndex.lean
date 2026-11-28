import EvenFiveSimultaneousOrders
import Mathlib.FieldTheory.Finite.Basic
namespace EvenFiveOrders
open Polynomial OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect exists_quot_mod)

/-- For an index divisible by five, the cyclotomic value can absorb at most
one five. The geometric sum of five terms is never zero modulo 25. -/
theorem cyclotomic_no25 {b : ℤ} {g : ℕ} (gp : 0<g) (non : b^g≠1) :
    ¬25∣((cyclotomic (5*g) ℤ).eval b).natAbs := by
  have proper : g ∈ (5*g).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩
  have val := eval_dvd (x:=b) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at val
  let x := b^g
  let Q := x^4+x^3+x^2+x+1
  have id : b^(5*g)-1=(x-1)*Q := by
    dsimp [x,Q]; rw [Nat.mul_comm 5 g,pow_mul]; ring
  rw [id] at val
  have dvdQ := (mul_dvd_mul_iff_left (sub_ne_zero.mpr non)).mp val
  intro bad
  have dv : (25:ℤ)∣(cyclotomic (5*g) ℤ).eval b := Int.natAbs_dvd_natAbs.mp (by simpa using bad)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd Q 25).mpr (dv.trans dvdQ)
  have tab : ∀ z : ZMod 25, z^4+z^3+z^2+z+1≠0 := by decide +kernel
  apply tab (x:ZMod 25)
  dsimp only [Q] at zero
  push_cast at zero
  exact zero

private theorem not_pure_five {x : ℕ} (big : 5<x) (no : ¬25∣x) :
    ∃ p, p.Prime ∧ p≠5 ∧ p∣x := by
  by_contra! none
  have only : ∀ {p}, Nat.Prime p → p∣x → p=5 := by
    intro p pp pd
    by_contra ne
    exact none p pp ne pd
  have eq := Nat.eq_prime_pow_of_unique_prime_dvd (show x≠0 by omega) only
  have high : 2≤x.primeFactorsList.length := by
    by_contra! small
    interval_cases h : x.primeFactorsList.length <;> simp at eq <;> omega
  exact no (eq ▸ (show 5^2 ∣ 5^x.primeFactorsList.length from pow_dvd_pow 5 high))

private theorem repeated_from_exponent {b u p : ℕ} (hu : Odd u) (pp : p.Prime)
    (pd : p∣u) (ps : p∣b^u+1) : p^2∣b^u+1 := by
  let : Fact p.Prime := ⟨pp⟩
  have op := hu.of_dvd_nat pd
  obtain ⟨k,hk⟩ := pd
  let A := b^k
  have he : b^u=A^p := by dsimp [A]; rw [hk,Nat.mul_comm p k,pow_mul]
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr ps
  rw [he] at hz
  push_cast at hz
  rw [ZMod.pow_card] at hz
  have pa : p ∣ A+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  obtain ⟨Q,H,M⟩ := exists_quot_mod (z:=A) op
  have MM : Q ≡ p [MOD p] := Nat.ModEq.of_dvd pa M
  have pq : p∣Q := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using MM)
  rw [he,Nat.add_comm (A^p) 1,H,pow_two]
  exact Nat.mul_dvd_mul pa pq

private theorem binary_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    2^(padicValNat 2 n)+1∣2*n := by
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  rw [←prod_eq_two_mul h,←Nat.factorization_def n Nat.prime_two,Nat.add_comm]
  exact Finset.dvd_prod_of_mem (fun p => 1+p^(n.factorization p)) two

/-- Recover a primitive witness even at indices divisible by five, when the
entire seed may contain arbitrarily many copies of five. -/
theorem exceptional_witness {n t d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (hm : padicValNat 2 n=2*t)
    (ht : Odd t) (hd : d∣t) (five : 5∣d) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣4^t+1 ∧ orderOf (4:ZMod p)=2*d := by
  have tp : 0<t := by have := Nat.odd_iff.mp ht; omega
  have dp := Nat.pos_of_dvd_of_pos hd tp
  have od := ht.of_dvd_nat hd
  let F := (cyclotomic (2*d) ℤ).eval 4
  obtain ⟨k,hk⟩ := five
  have kpos : 0<k := by omega
  have ds : 2*d=5*(2*k) := by rw [hk]; ring
  have no : ¬25∣F.natAbs := by
    dsimp [F]; rw [ds]
    exact cyclotomic_no25 (by omega) (ne_of_gt (one_lt_pow₀ (by decide) (by omega)))
  have ten : 10∣2*d := by exact ⟨k,by omega⟩
  have phib := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0<2*d)) (Nat.totient_dvd_of_dvd ten)
  change 4≤_ at phib
  have lower := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=4) (by omega) (by decide)
  have pb := Nat.pow_le_pow_right (by decide : 0<3) phib
  have large : 5<F.natAbs := by
    norm_num only [Nat.reduceSub,Nat.cast_ofNat] at lower
    change 3^_ < F.natAbs at lower
    omega
  obtain ⟨p,pp,p5,pf⟩ := not_pure_five large no
  have proper : d∈(2*d).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩
  have div := eval_divides_plus (b:=4) (by decide) dp _ (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper)
  have seed := pf.trans (div.trans (odd_divisor_seed ht hd))
  have p2 : p≠2 := by
    rintro rfl
    have even := (by decide : 2∣4).trans (dvd_pow_self 4 tp.ne')
    omega
  have bn := binary_dvd h
  rw [hm,pow_mul] at bn
  have pnd : ¬p∣d := by
    intro pd
    have repeated := repeated_from_exponent ht pp (pd.trans hd) seed
    have powdiv := repeated.trans (show 4^t+1∣2*n from bn)
    have pc := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2
    exact p5 ((hs p).mp ⟨pp,p2,pc.dvd_of_dvd_mul_left powdiv⟩)
  let : Fact p.Prime := ⟨pp⟩
  let : NeZero ((2*d:ℕ):ZMod p) := ⟨fun eq => (pp.dvd_mul.mp ((ZMod.natCast_eq_zero_iff _ _).mp eq)).elim
    (fun dv => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv)) pnd⟩
  have root : (cyclotomic (2*d) (ZMod p)).IsRoot (4:ZMod p) := by
    simpa [map_cyclotomic_int] using root_of_eval_prime (b:=4) (cyclotomic (2*d) ℤ) pf
  exact ⟨p,pp,p2,seed,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩

#print axioms cyclotomic_no25
#print axioms exceptional_witness
end EvenFiveOrders
