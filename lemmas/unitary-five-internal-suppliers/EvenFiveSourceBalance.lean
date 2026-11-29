import EvenFiveCoreModNine
namespace EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def simple (n : ℕ) := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5}:Finset ℕ))

private theorem residue_product {x : ℕ} (nz : x≠0)
    (allowed : ∀ s, s.Prime → s∣x → s≠2 → s≠5 → s%3=1) :
    x ≡ 2^(x.factorization 2+x.factorization 5) [MOD 3] := by
  induction x using induction_on_primes with
  | zero => contradiction
  | one => simp [Nat.ModEq]
  | prime_mul p a pp ih =>
    have an := right_ne_zero_of_mul nz
    have ua := ih an (fun s sp sd => allowed s sp (sd.trans (dvd_mul_left a p)))
    have up : p ≡ 2^(p.factorization 2+p.factorization 5) [MOD 3] := by
      by_cases p2 : p=2
      · subst p
        rw [Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣2)]
        decide
      by_cases p5 : p=5
      · subst p
        rw [Nat.prime_five.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣5)]
        decide
      have res := allowed p pp (dvd_mul_right p a) p2 p5
      rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => p2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp hd).symm),
          Nat.factorization_eq_zero_of_not_dvd (fun hd => p5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five pp).mp hd).symm)]
      exact res
    rw [Nat.factorization_mul pp.ne_zero an,Finsupp.add_apply,Finsupp.add_apply,
        show p.factorization 2+a.factorization 2+(p.factorization 5+a.factorization 5)=
             (p.factorization 2+p.factorization 5)+(a.factorization 2+a.factorization 5) by omega,pow_add]
    exact up.mul ua

/-- Except at the unique prime supplying three and at three itself, each
simple prime's successor has v₂+v₅ odd. This is a local constraint on every
source of five even when the Fermat core is composite. -/
theorem source_parity {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5)
    (pr : p%24=17) (pp : p.Prime) (pd : p∣2^(padicValNat 2 n)+1)
    (qm : q∈simple n) (q3 : q≠3) (other : q≠p) :
    q%3=1 ∧ Odd ((q+1).factorization 2+(q+1).factorization 5) := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,s4,_,_,_,_⟩ := facts hP (hK5 _) E
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have only {y : ℕ} (ym : y∈simple n) (res : y%3=2) : y=p :=
    s3 3 Nat.prime_three (by decide) (by decide) y ym p pm (by omega) (by omega)
  have qp := (hP q qm).1
  have qn : ¬3∣q := fun dv => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp dv).symm
  have qr : q%3=1 := by by_contra! no; exact other (only qm (by omega))
  have allowed (s : ℕ) (sp : s.Prime) (sd : s∣q+1) (snp : s≠2) (snf : s≠5) : s%3=1 := by
    have sm := s1 s sp snp (by simpa using snf) q qm sd
    have no3 : ¬3∣s := by intro dv; have := dv.trans sd; omega
    have notp : s≠p := by rintro rfl; exact s4 s sp snp (by simpa using snf) pd q qm sd
    by_contra! no
    exact notp (only sm (by omega))
  have res := residue_product (Nat.succ_ne_zero q) allowed
  refine ⟨qr,Nat.not_even_iff_odd.mp ?_⟩
  rintro ⟨k,hk⟩
  rw [hk,←two_mul,pow_mul] at res
  have one := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
  have fin := res.trans one
  simp only [one_pow,Nat.ModEq] at fin
  omega

/-- When 4 divides m, both seeds are coprime to 5 and the entire five
exponent is supplied by the successors of the simple prime components. -/
theorem five_accounting {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n) :
    ∑ q∈simple n, (q+1).factorization 5 = n.factorization 5 := by
  have eq := prod_eq_two_mul h
  have sum := congrArg (fun a : ℕ => a.factorization 5) eq
  change (∏ q∈n.primeFactors, (1+q^n.factorization q)).factorization 5 =
    (2*n).factorization 5 at sum
  rw [Nat.factorization_prod (fun p _ => by positivity),Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply] at sum
  have f2 : (2:ℕ).factorization 5=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [f2,zero_add] at sum
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have fiveD := (show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2)
  have five := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,fiveD,h.2.ne'⟩
  have e0 : 0<n.factorization 5 := Nat.prime_five.factorization_pos_of_dvd h.2.ne' fiveD
  obtain ⟨k,mk⟩ := four
  have t0 : (1+2^n.factorization 2).factorization 5=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.factorization_def n Nat.prime_two,mk,pow_mul]
    have mod5 := ((show 2^4 ≡ 1 [MOD 5] by decide).pow k).add_left 1
    simp only [one_pow,Nat.ModEq] at mod5
    omega
  have f0 : (1+5^n.factorization 5).factorization 5=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have := dvd_pow_self 5 e0.ne'
    omega
  let g := fun q => (1+q^n.factorization q).factorization 5
  change ∑q∈n.primeFactors, g q = _ at sum
  rw [←Finset.add_sum_erase _ g two] at sum
  have fm : 5∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,five⟩
  rw [←Finset.add_sum_erase _ g fm] at sum
  change g 2=0 at t0
  change g 5=0 at f0
  rw [t0,f0,zero_add,zero_add] at sum
  have setEq : simple n = (n.primeFactors.erase 2).erase 5 := by
    ext q; simp [simple,and_comm]
  rw [setEq]
  refine (Finset.sum_congr rfl ?_).trans sum
  intro q hh
  obtain ⟨not5,mem⟩ := Finset.mem_erase.mp hh
  obtain ⟨not2,mem⟩ := Finset.mem_erase.mp mem
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mem
  have pos := qp.factorization_pos_of_dvd h.2.ne' qd
  have small : n.factorization q=1 := by
    by_contra ne
    exact not5 ((hs q).mp ⟨qp,not2,(qp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
  simp only [g,small,pow_one,Nat.add_comm 1]

#print axioms source_parity
#print axioms five_accounting
end EvenFiveSource
