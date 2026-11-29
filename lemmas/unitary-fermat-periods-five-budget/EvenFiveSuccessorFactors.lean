import EvenFiveMersenneRestriction
namespace EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- For every nontrivial divisor d of the Mersenne exponent, the odd
quotient (2^d+1)/3 must be composite. Its potential residue modulo 5 is
incompatible with being a single simple prime. -/
theorem composite_quotient {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime)
    (hd : d∣2^((padicValNat 2 n).factorization 2)-1) (large : 1<d) :
    ¬((2^d+1)/3).Prime := by
  let r := (padicValNat 2 n).factorization 2
  let F := 2^(2^r)+1
  let K := 2^r-1
  let q := (2^d+1)/3
  change ¬q.Prime
  intro qp
  have dm := mersenne_divisors h hs four fp hd
  have odd := Nat.odd_iff.mpr (show d%2=1 by omega)
  have three := (show 3∣2+1 by decide).trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1)
  have eq : 2^d+1=3*q := by dsimp [q]; omega
  have md9 : 2^d%9=2^(d%6)%9 := by
    conv_lhs => rw [←Nat.mod_add_div d 6,pow_add,pow_mul]
    simp [Nat.mul_mod,Nat.pow_mod]
  rw [dm] at md9
  change 2^d%9=2 at md9
  have qmod3 : q%3=1 := by omega
  have eight := (show 8∣2^d from pow_dvd_pow 2 (by omega : 3≤d))
  have qmod8 : q%8=3 := by omega
  have md5 : 2^d%5=2^(d%4)%5 := by
    conv_lhs => rw [←Nat.mod_add_div d 4,pow_add,pow_mul]
    simp [Nat.mul_mod,Nat.pow_mod]
  have not4 : ¬5∣q+1 := by
    have opts : d%4=1 ∨ d%4=3 := by omega
    rcases opts with one|three
    · rw [one] at md5; change 2^d%5=2 at md5; omega
    · rw [three] at md5; change 2^d%5=3 at md5; omega
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  have pos := Nat.two_pow_pos r
  have ko : Odd K := Nat.odd_iff.mpr (by have := dvd_pow_self 2 (show r≠0 by omega); dsimp [K]; omega)
  have base := OddFiveSeeds.odd_divisor_seed (b:=2) ko (show d∣K from hd)
  have id : F+1=2*(2^K+1) := by
    dsimp [F,K]
    conv_lhs => lhs; lhs; rw [show 2^r=2^r-1+1 by omega,pow_succ]
    ring
  have qd : q∣F+1 := ((show q∣2^d+1 from eq ▸ dvd_mul_left q 3).trans base).trans (id ▸ dvd_mul_left _ _)
  obtain ⟨p,_,pp,pr,pf,pd,_⟩ := EvenFiveCompanion.companion h hs four
  have same : p=F := (Nat.prime_dvd_prime_iff_eq pp fp).mp pf
  subst p
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,_⟩ := facts hP (hK5 _) E
  have fm := s2 F fp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have qm := s1 q qp (by omega) (by simp only [Finset.mem_singleton]; omega) F fm qd
  have qv : (q+1).factorization 2=2 := by
    have l := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=q+1) (k:=2) (Nat.succ_ne_zero q)).mp (by change 4∣q+1; omega)
    have u : ¬3≤(q+1).factorization 2 := fun bad => (show ¬8∣q+1 by omega)
      ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr bad)
    omega
  have q5 := Nat.factorization_eq_zero_of_not_dvd not4
  have par := (source_parity h hs pr fp pd qm (by omega) (by omega)).2
  rw [qv,q5] at par
  exact (by decide : ¬Odd (2+0)) par

/-- Every index divisible by five is impossible when the core is prime.
The primality certificate concerns only a 30-bit number. -/
theorem index_not_five {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime) :
    ¬5∣(padicValNat 2 n).factorization 2 := by
  intro hd
  have step := Nat.pow_sub_one_dvd_pow_sub_one 2 hd
  apply composite_quotient h hs four fp (d:=31) step (by decide)
  change Nat.Prime 715827883
  refine lucas_primality 715827883 (5:ZMod 715827883) ?_ (fun q qp qd => ?_)
  · rw [show 715827883-1=715827882 by decide]
    reduce_mod_char
  · have f : 715827883-1 = [2,3,7,11,31,151,331].prod := by decide
    rw [f] at qd
    obtain ⟨v,vm,dv⟩ := (Prime.dvd_prod_iff qp.prime).mp qd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at vm
    rcases vm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      have eq := (Nat.prime_dvd_prime_iff_eq qp (by norm_num)).mp dv <;>
      subst q <;> norm_num only [Nat.reduceSub,Nat.reduceDiv] <;> reduce_mod_char <;> decide

#print axioms composite_quotient
#print axioms index_not_five
end EvenFiveSource
