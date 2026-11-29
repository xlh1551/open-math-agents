import EvenFiveSourceIndex
namespace EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- In the prime Fermat case every divisor of the companion Mersenne
number is 1 modulo 6. The restriction is uniform over all indices. -/
theorem mersenne_divisors {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime)
    (dd : d∣2^((padicValNat 2 n).factorization 2)-1) : d%6=1 := by
  let r := (padicValNat 2 n).factorization 2
  let F := 2^(2^r)+1
  let K := 2^r-1
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  have pos := Nat.two_pow_pos r
  have ko : Odd K := Nat.odd_iff.mpr (by have := dvd_pow_self 2 (show r≠0 by omega); dsimp [K]; omega)
  have dd' : d∣K := dd
  have od := ko.of_dvd_nat dd'
  have dp : 0<d := by have := Nat.odd_iff.mp od; omega
  have base := OddFiveSeeds.odd_divisor_seed (b:=2) ko dd'
  have id : F+1=2*(2^K+1) := by
    dsimp [F,K]
    conv_lhs => lhs; lhs; rw [show 2^r=2^r-1+1 by omega,pow_succ]
    ring
  have part : 2^d+1∣F+1 := id ▸ base.mul_left _
  obtain ⟨p,_,pp,pr,pf,pd,no9,_⟩ := EvenFiveCompanion.companion h hs four
  have eq : p=F := (Nat.prime_dvd_prime_iff_eq pp fp).mp pf
  subst p
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,_⟩ := facts hP (hK5 _) E
  have fm := s2 F fp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have bad5 : ¬5∣F+1 := by
    obtain ⟨k,hk⟩ := (show 4∣2^r from pow_dvd_pow 2 high)
    dsimp [F]
    rw [hk,pow_mul]
    have v := ((show 2^4 ≡ 1 [MOD 5] by decide).pow k).add_right 2
    simp only [one_pow,Nat.ModEq] at v
    omega
  have bad2 : ¬2∣2^d+1 := by have := dvd_pow_self 2 dp.ne'; omega
  have md : 2^d%9=2^(d%6)%9 := by
    conv_lhs => rw [←Nat.mod_add_div d 6,pow_add,pow_mul]
    simp [Nat.mul_mod,Nat.pow_mod]
  have remodd := Nat.odd_iff.mp od
  by_contra ne
  have cases : d%6=3 ∨ d%6=5 := by omega
  rcases cases with three|five
  · rw [three] at md
    have div : 9∣2^d+1 := by change 2^d%9=8 at md; omega
    exact no9 (div.trans part)
  · rw [five] at md
    change 2^d%9=5 at md
    let a := (2^d+1)/3
    have dec : 2^d+1=3*a := by dsimp [a]; omega
    have ar : a%3=2 := by dsimp [a]; omega
    obtain ⟨s,sp,sa,sr⟩ := exists_prime_mod3 _ ar
    have st := sa.trans (show a∣2^d+1 from ⟨3,dec.trans (Nat.mul_comm _ _)⟩)
    have sf := st.trans part
    have sn2 : s≠2 := fun e => bad2 (e ▸ st)
    have sn5 : s≠5 := fun e => bad5 (e ▸ sf)
    have sm := s1 s sp sn2 (by simpa using sn5) F fm sf
    have same := s3 3 Nat.prime_three (by decide) (by decide) s sm F fm (by omega) (by omega)
    have div : F∣F+1 := same ▸ sf
    have one : F∣1 := (Nat.dvd_add_iff_right (dvd_refl F)).mpr div
    exact fp.not_dvd_one one

#print axioms mersenne_divisors
end EvenFiveSource
