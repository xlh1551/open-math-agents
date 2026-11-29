import EvenFiveGenericOrders
import Mathlib.FieldTheory.Finite.Basic
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem prime_three_mod_four (v : ℕ) (hv : v%4=3) :
    ∃ q, q.Prime ∧ q∣v ∧ q%4=3 := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    have pp := Nat.minFac_prime (show v≠1 by omega)
    have pd := Nat.minFac_dvd v
    have po := Nat.odd_iff.mp ((Nat.odd_iff.mpr (show v%2=1 by omega)).of_dvd_nat pd)
    by_cases good : v.minFac%4=3
    · exact ⟨_,pp,pd,good⟩
    obtain ⟨k,eq⟩ := pd
    have one : v.minFac%4=1 := by omega
    have modk : k%4=3 := by
      have a : (v.minFac*k)%4=3 := by rw [←eq]; exact hv
      rwa [Nat.mul_mod,one,one_mul,Nat.mod_mod] at a
    have small : k<v := by
      have two := pp.two_le
      have pos : 0<k := by omega
      rw [eq]
      nlinarith
    obtain ⟨q,qp,qd,qr⟩ := ih k small modk
    exact ⟨q,qp,qd.trans ⟨v.minFac,eq.trans (Nat.mul_comm _ _)⟩,qr⟩

private theorem binary_eight {p b j : ℕ} (pp : p.Prime) (p2 : p≠2) (four : 4∣j)
    (seed : p∣b^j+1) : p%8=1 := by
  obtain ⟨k,rfl⟩ := four
  let : Fact p.Prime := ⟨pp⟩
  let x : ZMod p := (b:ZMod p)^k
  have neg : x^4 = -1 := by
    have hv := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    push_cast at hv
    dsimp [x]
    rw [←pow_mul,Nat.mul_comm]
    linear_combination hv
  have ord4 : orderOf (x^4)=2*1 := by
    rw [neg]
    simp [orderOf_neg_one,ringChar.eq (ZMod p) p,p2]
  have ord := EvenFiveOrders.lift_order x 2 1 ord4
  have nz : x≠0 := by
    rintro z
    rw [z,zero_pow (by decide : 4≠0)] at neg
    simp at neg
  have dv := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dv
  change 8∣p-1 at dv
  have := pp.two_le
  omega

/-- A binary seed prime p=17 modulo 24 must spend its unique factor of 3
together with another simple prime q=7 modulo 12. Both 3 and q occur
outside the two seed numbers. -/
theorem companion {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    ∃ p q : ℕ, p.Prime ∧ p%24=17 ∧ p∣2^(2^((padicValNat 2 n).factorization 2))+1 ∧
      p∣2^(padicValNat 2 n)+1 ∧ ¬9∣p+1 ∧
      q.Prime ∧ q%12=7 ∧ 6*q∣p+1 ∧ 3∣n ∧ q∣n ∧
      ¬q∣2^(padicValNat 2 n)+1 ∧ ¬q∣5^(n.factorization 5)+1 := by
  let m := padicValNat 2 n
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  obtain ⟨j,mj⟩ := four
  let r := m.factorization 2
  have high : 2≤r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp (show 2^2∣m from ⟨j,mj⟩)
  have step : 2∣2^r := dvd_pow_self 2 (by omega)
  obtain ⟨k,hk⟩ := step
  have mod3 : (2^(2^r)+1)%3=2 := by
    rw [hk,pow_mul]
    have M := ((show 2^2 ≡ 1 [MOD 3] by decide).pow k).add (Nat.ModEq.refl 1)
    simpa [Nat.ModEq] using M
  obtain ⟨p,pp,pf,pr⟩ := exists_prime_mod3 _ mod3
  have odd := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two mp.ne' (even_iff_two_dvd.mp ev))
  have div := odd.nat_add_dvd_pow_add_pow (2^(2^r)) 1
  rw [one_pow,←pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at div
  have pd := pf.trans div
  have p2 : p≠2 := by rintro rfl; have := dvd_pow_self 2 mp.ne'; change 2∣2^(padicValNat 2 n)+1 at pd; omega
  have mod8 := binary_eight pp p2 (show 4∣m from ⟨j,mj⟩) pd
  have p24 : p%24=17 := by omega
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,s4,_,s6,_,s8⟩ := facts hP (hK5 _) E
  have pm := s2 p pp p2 (by simp only [Finset.mem_singleton]; omega) pd
  have th : 3∣p+1 := by omega
  have once := s6 3 Nat.prime_three (by decide) (by decide) p pm
  let z := (p+1)/6
  have pz : p+1=6*z := by dsimp [z]; omega
  obtain ⟨q,qp,qd,qr⟩ := prime_three_mod_four z (by dsimp [z]; omega)
  have q3 : q≠3 := by rintro rfl; omega
  have q2 : q≠2 := by omega
  have q5 : q∉({5}:Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  have qp1 := qd.trans (show z∣p+1 from ⟨6,pz.trans (Nat.mul_comm _ _)⟩)
  have qm := s1 q qp q2 q5 p pm qp1
  have not2 : q%3≠2 := by
    intro two
    have eq := s3 3 Nat.prime_three (by decide) (by decide) p pm q qm th (by omega)
    omega
  have not0 : ¬3∣q := fun dq => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp dq).symm
  have tm := s1 3 Nat.prime_three (by decide) (by decide) p pm th
  have q6 : 6*q∣p+1 := pz ▸ Nat.mul_dvd_mul_left 6 qd
  refine ⟨p,q,pp,p24,pf,pd,once,qp,by omega,q6,?_,?_,?_,?_⟩
  · exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp tm).1)
  · exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp qm).1)
  · intro sd; exact s4 q qp q2 q5 sd p pm qp1
  · intro sd; exact s8 q qp q2 q5 (by simpa only [Nat.add_comm 1] using sd) p pm qp1

#print axioms companion
end EvenFiveCompanion
