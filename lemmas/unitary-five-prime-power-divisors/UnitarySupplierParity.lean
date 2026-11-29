import EvenFiveSourceBalance
namespace UnitarySupplierParity
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

-- Induction on the prime factors, as in the residue calculation of EvenFiveSource.
private theorem factor_residue {x : ℕ} (nz : x≠0)
    (all : ∀ s, s.Prime → s∣x → s≠2 → s≠5 → s%3=1) :
    x ≡ 2^(x.factorization 2+x.factorization 5) [MOD 3] := by
  induction x using induction_on_primes with
  | zero => contradiction
  | one => simp [Nat.ModEq]
  | prime_mul p a pp ih =>
    have an := right_ne_zero_of_mul nz
    have ua := ih an (fun s sp sd => all s sp (sd.trans (dvd_mul_left a p)))
    have up : p ≡ 2^(p.factorization 2+p.factorization 5) [MOD 3] := by
      by_cases p2 : p=2
      · subst p
        rw [Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣2)]
        decide
      by_cases p5 : p=5
      · subst p
        rw [Nat.prime_five.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣5)]
        decide
      have rr := all p pp (dvd_mul_right p a) p2 p5
      rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => p2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp hd).symm),
          Nat.factorization_eq_zero_of_not_dvd (fun hd => p5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five pp).mp hd).symm)]
      exact rr
    rw [Nat.factorization_mul pp.ne_zero an,Finsupp.add_apply,Finsupp.add_apply,
        show p.factorization 2+a.factorization 2+(p.factorization 5+a.factorization 5)=
             (p.factorization 2+p.factorization 5)+(a.factorization 2+a.factorization 5) by omega,pow_add]
    exact up.mul ua

private theorem odd_of_two {x a : ℕ} (r : x ≡ 2^a [MOD 3]) (v : x%3=2) : Odd a := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k,hk⟩
  rw [hk,←two_mul,pow_mul] at r
  have z := r.trans ((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k)
  simp only [one_pow,Nat.ModEq] at z
  omega

private theorem even_of_one {x a : ℕ} (r : x ≡ 2^a [MOD 3]) (v : x%3=1) : Even a := by
  apply Nat.not_odd_iff_even.mp
  rintro ⟨k,hk⟩
  rw [hk,pow_succ,pow_mul] at r
  have z := r.trans (((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k).mul_right 2)
  simp only [one_pow,one_mul,Nat.ModEq] at z
  omega

def flagged (q : ℕ) := Even ((q+1).factorization 2+(q+1).factorization 5)

def descendsToThree (n q : ℕ) := ∃ s∈simple n, s%3=2 ∧ s∣q+1

theorem source_criterion {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (qm : q∈simple n) (qr : q%3=1) :
    flagged q ↔ descendsToThree n q := by
  obtain ⟨hp,_,E⟩ := setup h hs
  obtain ⟨edge,_,uniq,_,_,sq,_,_⟩ := facts hp (hK5 _) E
  have qr2 : (q+1)%3=2 := by omega
  constructor
  · intro ev
    by_contra no
    have res := factor_residue (x:=q+1) (Nat.succ_ne_zero _) (by
      intro s sp sd s2 s5
      have sm := edge s sp s2 (by simpa using s5) q qm sd
      have bad : s%3≠2 := fun r => no ⟨s,sm,r,sd⟩
      have three : ¬3∣s := fun dv => (show ¬3∣q+1 by omega) (dv.trans sd)
      omega)
    exact (Nat.not_even_iff_odd.mpr (odd_of_two res qr2)) ev
  · rintro ⟨s,sm,sr,sd⟩
    obtain ⟨b,hb⟩ := sd
    have sp := (hp s sm).1
    have sn := (hp s sm).2
    have s5 : s≠5 := by simpa only [simple,Finset.mem_filter,Finset.mem_singleton] using (Finset.mem_filter.mp sm).2
    have bn : b≠0 := by intro eq;rw [eq,mul_zero] at hb;omega
    have bd : b∣q+1 := ⟨s,hb.trans (Nat.mul_comm ..)⟩
    have noS : ¬s∣b := fun sb => sq s sp sn (by simpa using s5) q qm (hb ▸ Nat.mul_dvd_mul_left s sb)
    have res := factor_residue bn (by
      intro t tp td t2 t5
      have tq := td.trans bd
      have tm := edge t tp t2 (by simpa using t5) q qm tq
      have other : t≠s := fun eq => noS (eq ▸ td)
      have bad : t%3≠2 := fun rr => other (uniq 3 Nat.prime_three (by decide) (by decide) t tm s sm (by omega) (by omega))
      have three : ¬3∣t := fun dv => (show ¬3∣q+1 by omega) (dv.trans tq)
      omega)
    have rem : b%3=1 := by
      rw [hb,Nat.mul_mod,sr] at qr2
      omega
    have ev := even_of_one res rem
    have z2 := Nat.factorization_eq_zero_of_not_dvd (fun hd => sn ((Nat.prime_dvd_prime_iff_eq Nat.prime_two sp).mp hd).symm)
    have z5 := Nat.factorization_eq_zero_of_not_dvd (fun hd => s5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five sp).mp hd).symm)
    simpa only [flagged,hb,Nat.factorization_mul sp.ne_zero bn,Finsupp.add_apply,z2,z5,zero_add] using ev

theorem unique_flagged {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5)
    (pm : p∈simple n) (qm : q∈simple n) (pr : p%3=1) (qr : q%3=1)
    (pf : flagged p) (qf : flagged q) : p=q := by
  obtain ⟨s,sm,sr,sp⟩ := (source_criterion h hs pm pr).mp pf
  obtain ⟨t,tm,tr,tq⟩ := (source_criterion h hs qm qr).mp qf
  obtain ⟨hp,_,E⟩ := setup h hs
  obtain ⟨_,_,uniq,_⟩ := facts hp (hK5 _) E
  have same := uniq 3 Nat.prime_three (by decide) (by decide) s sm t tm (by omega) (by omega)
  subst t
  exact uniq s (hp s sm).1 (hp s sm).2 (Finset.mem_filter.mp sm).2 p pm q qm sp tq
end UnitarySupplierParity
