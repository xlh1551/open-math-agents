import FermatCofactorCharacter
import Mathlib.Algebra.BigOperators.Ring.Nat
namespace FermatIndexClosure
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem extra_source {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (pp : p.Prime) (pr : p%24=17) (pd : p∣2^(padicValNat 2 n)+1) (no : ¬5∣p+1)
    (qm : q∈simple n) (odd : Odd ((q+1).factorization 5)) :
    ∃ s∈simple n, s≠q ∧ s%60=19 ∧ Odd ((s+1).factorization 5) := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,s2,_,_,_,_,_,s8⟩ := facts hP (hK5 _) E
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have even : Even (n.factorization 5) := by
    by_contra notEven
    have bad := Nat.not_even_iff_odd.mp notEven
    have th : 3∣1+5^(n.factorization 5) := (show 3∣5+1 by decide).trans
      (by simpa only [one_pow,Nat.add_comm 1] using bad.nat_add_dvd_pow_add_pow 5 1)
    exact s8 3 Nat.prime_three (by decide) (by decide) th p pm (by omega)
  let B := (simple n).filter (fun y => Odd ((y+1).factorization 5))
  have ev : Even B.card := (Finset.even_sum_iff_even_card_odd (s:=simple n) _).mp
    ((five_accounting h hs four) ▸ even)
  have qb : q∈B := Finset.mem_filter.mpr ⟨qm,odd⟩
  have pos := Finset.card_pos.mpr ⟨q,qb⟩
  obtain ⟨s,mem,ne⟩ := Finset.exists_mem_ne (s:=B) (by have := Nat.even_iff.mp ev; omega : 1<B.card) q
  obtain ⟨sm,so⟩ := Finset.mem_filter.mp mem
  have five : 5∣s+1 := by
    by_contra fail
    rw [Nat.factorization_eq_zero_of_not_dvd fail] at so
    exact (by decide : ¬Odd 0) so
  have diff : s≠p := fun eq => no (eq ▸ five)
  obtain ⟨smod,sv⟩ := source_parity h hs pr pp pd sm (by omega) diff
  have ntwo := Nat.odd_iff.mp ((hP s sm).1.odd_of_ne_two (hP s sm).2)
  have vp : 0<(s+1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero s) (show 2∣s+1 by omega)
  have ge {u v : ℕ} (a : Odd (u+v)) (b : Odd v) (c : 0<u) : 2≤u := by
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := b
    omega
  have dv := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (Nat.succ_ne_zero s)).mpr (ge sv so vp)
  change 4∣s+1 at dv
  exact ⟨s,sm,ne,by omega,so⟩

private theorem five_test {p K H r : ℕ} (high : 2≤r)
    (split : p*K=2^(2^r)+1) (half : K+1=2*H) (sq5 : IsSquare (H:ZMod 5)) : ¬5∣p+1 := by
  intro wrong
  obtain ⟨t,ht⟩ := (show 4∣2^r from pow_dvd_pow 2 high)
  have fr : (2^(2^r)+1)%5=2 := by
    rw [ht,pow_mul]
    have mod := ((show 2^4 ≡ 1 [MOD 5] by decide).pow t).add_right 1
    simpa [Nat.ModEq] using mod
  have pmod : p%5=4 := by omega
  rw [←split,Nat.mul_mod,pmod] at fr
  have hh : H%5=2 := by omega
  have he : (H:ZMod 5)=2 := by
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff' H 2 5).mpr hh
  rw [he] at sq5
  exact (by decide +kernel : ¬IsSquare (2:ZMod 5)) sq5

/-- For every core, paired prime sources of five are forced unless half
of the cofactor's successor has a nonsquare prime factor of odd multiplicity,
detected modulo 5 or modulo a companion of the exceptional core prime. -/
theorem two_sources_or_nonresidue {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    let r := (padicValNat 2 n).factorization 2
    ∃ p q K H : ℕ, p.Prime ∧ p%24=17 ∧ p*K=2^(2^r)+1 ∧ K+1=2*H ∧
      q∈simple n ∧ q.Prime ∧ 6*q∣p+1 ∧
      ((q%120=19 ∧ Odd ((q+1).factorization 5) ∧
        ∃ s∈simple n, s≠q ∧ s%60=19 ∧ Odd ((s+1).factorization 5)) ∨
       (∃ l∈H.primeFactors, l≠2 ∧ Odd (H.factorization l) ∧
          (¬IsSquare (l:ZMod 5) ∨ ¬IsSquare (l:ZMod q)))) := by
  obtain ⟨p,q,K,H,pp,pr,pd,split,half,Hmod,qm,qp,dq,rest⟩ := cofactor_alternative h hs four
  refine ⟨p,q,K,H,pp,pr,split,half,qm,qp,dq,?_⟩
  rcases rest with ⟨qr,odd,_⟩|⟨_,l,mem,l2,od,ns⟩
  · by_cases sq5 : IsSquare (H:ZMod 5)
    · have pos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
      rw [Nat.factorization_def n Nat.prime_two] at pos
      have no := five_test ((Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp four) split half sq5
      exact Or.inl ⟨qr,odd,extra_source h hs four pp pr pd no qm odd⟩
    · obtain ⟨l,mem,od,ns⟩ := odd_nonsquare_factor (by omega : H≠0) sq5
      have dv := Nat.dvd_of_mem_primeFactors mem
      exact Or.inr ⟨l,mem,by rintro rfl; omega,od,Or.inl ns⟩
  · exact Or.inr ⟨l,mem,l2,od,Or.inr ns⟩

#print axioms two_sources_or_nonresidue
end FermatIndexClosure
