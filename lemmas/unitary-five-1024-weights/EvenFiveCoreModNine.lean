import EvenFiveCoreFilters
import Mathlib.Data.Nat.Factorization.Induction
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem not_one_factor {b : ℕ} (bn : b≠0) (bad : b%9≠1) :
    ∃ q, q.Prime ∧ q∣b ∧ q%9≠1 := by
  by_contra! none
  apply bad
  have prod : ∀ b : ℕ, b≠0 → (∀ q, q.Prime → q∣b → q%9=1) → b%9=1 := by
    apply induction_on_primes
    · simp
    · intro _ _; decide
    · intro p a pp ih nz all
      have pa := all p pp (dvd_mul_right p a)
      have aa := ih (right_ne_zero_of_mul nz) (fun q qp qd => all q qp (qd.trans (dvd_mul_left a p)))
      rw [Nat.mul_mod,pa,aa]
  exact prod b bn none

/-- For every even Fermat index, the forced second core prime is 4 or 7
modulo nine. The first core prime is 17 modulo 24 and cannot be 8 modulo nine. -/
theorem second_residue {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (even : 2∣(padicValNat 2 n).factorization 2) :
    let r := (padicValNat 2 n).factorization 2
    ∃ p q : ℕ, p.Prime ∧ p%24=17 ∧ ¬9∣p+1 ∧ p∣2^(2^r)+1 ∧
      q.Prime ∧ (q%9=4 ∨ q%9=7) ∧ q∣2^(2^r)+1 ∧ p≠q := by
  let m := padicValNat 2 n
  let r := m.factorization 2
  let F := 2^(2^r)+1
  obtain ⟨p,_,pp,pr,pF,pd,p9,_⟩ := companion h hs four
  obtain ⟨b,hb⟩ := (show p∣F from pF)
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  have v9 : 9∣F+1 := (show 9∣2^(2^2)+2 by decide).trans (successor_divides even (by omega))
  have bn : b≠0 := by rintro rfl; rw [mul_zero] at hb; exact (Nat.succ_ne_zero _) hb
  have bad : b%9≠1 := by
    intro one
    have val : (p*b)%9=8 := by rw [←hb]; omega
    rw [Nat.mul_mod,one,mul_one,Nat.mod_mod] at val
    omega
  obtain ⟨q,qp,qd,qr⟩ := not_one_factor bn bad
  have qF : q∣F := qd.trans ⟨p,hb.trans (Nat.mul_comm _ _)⟩
  have odd := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two mp.ne' (even_iff_two_dvd.mp ev))
  have div := odd.nat_add_dvd_pow_add_pow (2^(2^r)) 1
  rw [one_pow,←pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at div
  have qd2 := qF.trans (show F∣2^m+1 from div)
  have q2 : q≠2 := by rintro rfl; have := dvd_pow_self 2 (show m≠0 from mp.ne'); omega
  have q5 : q≠5 := by
    rintro rfl
    obtain ⟨j,hj⟩ := (show 4∣m from four)
    rw [hj,pow_mul] at qd2
    have mod5 := ((show 2^4 ≡ 1 [MOD 5] by decide).pow j).add (Nat.ModEq.refl 1)
    simp only [one_pow,Nat.ModEq] at mod5
    omega
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,s2,s3,_,s5,_⟩ := facts hP (hK5 _) E
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have qm := s2 q qp q2 (by simpa using q5) qd2
  have ne : p≠q := by
    rintro rfl
    have sq : p*p∣F := hb ▸ Nat.mul_dvd_mul_left p qd
    exact s5 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) (sq.trans div)
  have non2 : q%3≠2 := by
    intro wrong
    exact ne (s3 3 Nat.prime_three (by decide) (by decide) p pm q qm (by omega) (by omega))
  have non0 : ¬3∣q := fun w => by have := w.trans qF; omega
  exact ⟨p,q,pp,pr,p9,pF,qp,by omega,qF,ne⟩

#print axioms second_residue
end EvenFiveCompanion
