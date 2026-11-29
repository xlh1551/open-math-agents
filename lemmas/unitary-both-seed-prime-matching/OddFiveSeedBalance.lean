import UnitaryFermatCore
import Mathlib.Data.Nat.Squarefree
namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- At an odd exponent of the repeated five, both binomial components together
are squarefree, including at the exceptional primes two and five. -/
theorem joint_squarefree {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5)) :
    ∃ t : ℕ, padicValNat 2 n=2*t ∧ Odd t ∧ ¬5∣t ∧
      Squarefree ((4^t+1)*(5^(n.factorization 5)+1)) := by
  let m := padicValNat 2 n
  let e := n.factorization 5
  obtain ⟨hP,h5,E⟩ := setup h hs
  change (2^m+1)*(1+5^e)*_ = _ at E
  have d3 : 3∣1+5^e := (show 3∣5+1 by decide).trans (by simpa [Nat.add_comm] using he.nat_add_dvd_pow_add_pow 5 1)
  obtain ⟨_,s2,_,_,_,_,_,s8⟩ := facts hP (hK5 _) E
  obtain ⟨ev,fermat,_⟩ := UnitaryFermatCore.fermat_core h Nat.prime_five hs (by decide) he
  have twod := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at twod
  have mp : 0<m := twod
  have hfac := Nat.ordProj_mul_ordCompl_eq_self m 2
  have od : Odd (m / 2^(m.factorization 2)) := Nat.not_even_iff_odd.mp (fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two mp.ne' (even_iff_two_dvd.mp h))
  have oddmul := od.nat_add_dvd_pow_add_pow (2^(2^(m.factorization 2))) 1
  rw [one_pow,← pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at oddmul
  have seed5 : 5∣2^m+1 := fermat.trans oddmul
  let t := m/2
  have m2 : m=2*t := by have := Nat.even_iff.mp ev; dsimp [m,t] at *; omega
  have ho : Odd t := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    have hmk : m=4*k := by omega
    rw [hmk,pow_mul] at seed5
    have hmod := ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow k).add (Nat.ModEq.refl 1)
    simp only [one_pow,Nat.ModEq] at hmod
    omega
  have bt : 2^m=4^t := by rw [m2,pow_mul]; rfl
  have ht5 : ¬5∣t := by
    rintro ⟨j,hj⟩
    have jo : Odd j := ho.of_dvd_nat (show j ∣ t from ⟨5,hj.trans (Nat.mul_comm _ _)⟩)
    have hd := jo.nat_add_dvd_pow_add_pow (4^5) 1
    rw [one_pow,←pow_mul,←hj,←bt] at hd
    have p41 := s2 41 (by decide) (by decide) (by decide) ((show 41∣4^5+1 by decide).trans hd)
    exact s8 3 Nat.prime_three (by decide) (by decide) d3 41 p41 (by decide)
  refine ⟨t,m2,ho,ht5,Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro p pp bad
  change p*p ∣ (4^t+1)*(5^e+1) at bad
  by_cases two : p=2
  · subst p
    have tpos : t≠0 := by omega
    have h4 := dvd_pow_self 4 tpos
    have h5mod := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
    have hx := (show 4^t+1 ≡ 1 [MOD 4] by change (4^t+1)%4=1%4; omega).mul (h5mod.add (Nat.ModEq.refl 1))
    simp only [one_pow,Nat.ModEq] at hx
    omega
  by_cases five : p=5
  · subst p
    obtain ⟨Q,H,M⟩ := exists_quot_mod (z:=4) ho
    change Q%5=t%5 at M
    have en : e≠0 := by have := Nat.odd_iff.mp he; dsimp [e]; omega
    have hf : ¬5∣5^e+1 := by have := dvd_pow_self 5 en; omega
    have c : Nat.Coprime (5*5) (5^e+1) := (Nat.prime_five.coprime_iff_not_dvd.mpr hf).mul_left (Nat.prime_five.coprime_iff_not_dvd.mpr hf)
    have dv := c.dvd_of_dvd_mul_right bad
    omega
  · apply S_sq hP (hK5 _) E pp two (by simpa using five)
    rw [bt,Nat.add_comm 1 (5^e)]
    exact bad.mul_right _
#print axioms joint_squarefree
end OddFiveSeeds
