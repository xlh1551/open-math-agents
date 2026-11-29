import EvenFiveCompanion
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private def F (r : ℕ) := 2^(2^r)+1

/-- Passing to a multiple of the Fermat index preserves divisors of its
successor. This applies to a factor of p+1 when the Fermat seed is prime. -/
theorem successor_divides {j r : ℕ} (jr : j∣r) (rp : 0<r) :
    2^(2^j)+2 ∣ 2^(2^r)+2 := by
  have dv := Nat.pow_sub_one_dvd_pow_sub_one 2 jr
  obtain ⟨k,hk⟩ := dv
  have ro : Odd (2^r-1) := Nat.odd_iff.mpr (by
    have := dvd_pow_self 2 rp.ne'
    have := Nat.two_pow_pos r
    omega)
  have ko := ro.of_dvd_nat (show k∣2^r-1 from ⟨_,hk.trans (Nat.mul_comm _ _)⟩)
  have powdiv := ko.nat_add_dvd_pow_add_pow (2^(2^j-1)) 1
  rw [one_pow,←pow_mul,←hk] at powdiv
  have id (a : ℕ) : 2^(2^a)+2 = 2*(2^(2^a-1)+1) := by
    have v := Nat.two_pow_pos a
    conv_lhs => lhs; rw [show 2^a=2^a-1+1 by omega,pow_succ]
    ring
  rw [id,id]
  exact Nat.mul_dvd_mul_left 2 powdiv

/-- If 4 divides m=v₂(n), a prime Fermat seed at r=v₂(m) requires
the index r to be indivisible by both 2 and 3. -/
theorem prime_index_filter {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (four : 4∣padicValNat 2 n) :
    let r := (padicValNat 2 n).factorization 2
    (2^(2^r)+1).Prime → ¬2∣r ∧ ¬3∣r := by
  let m := padicValNat 2 n
  let r := m.factorization 2
  change (F r).Prime → ¬2∣r ∧ ¬3∣r
  intro hp
  obtain ⟨p,q,pp,modp,core,seed,no9,_⟩ := companion h hs four
  have eq := (Nat.prime_dvd_prime_iff_eq pp hp).mp core
  subst p
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  have rp : 0<r := by omega
  constructor
  · intro even
    exact no9 ((show 9∣2^(2^2)+2 by decide).trans (successor_divides even rp))
  · intro three
    have d43 : 43∣F r+1 := (show 43∣2^(2^3)+2 by decide).trans (successor_divides three rp)
    obtain ⟨hP,_,E⟩ := setup h hs
    obtain ⟨s1,s2,s3,_⟩ := facts hP (hK5 _) E
    have pm := s2 (F r) hp (by omega) (by simp only [Finset.mem_singleton]; omega) seed
    have h43 := s1 43 (by decide) (by decide) (by decide) _ pm d43
    have h11 := s1 11 (by decide) (by decide) (by decide) _ h43 (by decide)
    have same := s3 3 Nat.prime_three (by decide) (by decide) _ pm 11 h11 (by omega) (by decide)
    omega

#print axioms successor_divides
#print axioms prime_index_filter
end EvenFiveCompanion
