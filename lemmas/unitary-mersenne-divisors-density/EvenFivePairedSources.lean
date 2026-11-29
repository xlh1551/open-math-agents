import EvenFiveSourceBalance
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Algebra.BigOperators.Ring.Nat

namespace EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem forced_even {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5)
    (pm : p∈simple n) (pr : p%24=17) : Even (n.factorization 5) := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,_,_,_,_,_,s8⟩ := facts hP (hK5 _) E
  by_contra notEven
  have odd := Nat.not_even_iff_odd.mp notEven
  have th : 3∣1+5^(n.factorization 5) := (show 3∣5+1 by decide).trans
    (by simpa only [one_pow,Nat.add_comm 1] using odd.nat_add_dvd_pow_add_pow 5 1)
  exact s8 3 Nat.prime_three (by decide) (by decide) th p pm (by omega)

private theorem mod_five_square {p a : ℕ} (eq : p=a*a+1) : ¬5∣p+1 := by
  have tab : ∀ k : Fin 5, (k.val*k.val+2)%5≠0 := by decide
  have neq := tab ⟨a%5,Nat.mod_lt _ (by decide)⟩
  have rem : (p+1)%5=(a%5*(a%5)+2)%5 := by
    rw [eq,show a*a+1+1=a*a+2 by omega]
    exact Nat.ModEq.add_right 2 ((Nat.mod_modEq a 5).symm.mul (Nat.mod_modEq a 5).symm)
  intro dv
  exact neq (rem ▸ Nat.mod_eq_zero_of_dvd dv)

private theorem two_sources {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (pr : p%24=17) (pp : p.Prime) (pd : p∣2^(padicValNat 2 n)+1)
    (pn : ¬5∣p+1) (qm : q∈simple n) (q3 : q%8=3) (qclass : q%12=7) :
    q%120=19 ∧ Odd ((q+1).factorization 5) ∧
      ∃ s∈simple n, s≠q ∧ s%60=19 ∧ Odd ((s+1).factorization 5) := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,s2,_⟩ := facts hP (hK5 _) E
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have qp := (hP q qm).1
  have qn := Nat.succ_ne_zero q
  have qv : (q+1).factorization 2=2 := by
    have l := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=q+1) (k:=2) qn).mp (by change 4∣q+1; omega)
    have u : ¬3≤(q+1).factorization 2 := fun bad => (show ¬8∣q+1 by omega)
      ((Nat.prime_two.pow_dvd_iff_le_factorization qn).mpr bad)
    omega
  have oq := (source_parity h hs pr pp pd qm (by omega) (by omega)).2
  rw [qv] at oq
  have qfive : Odd ((q+1).factorization 5) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp oq; omega)
  have qd5 : 5∣q+1 := by
    by_contra fail
    rw [Nat.factorization_eq_zero_of_not_dvd fail] at qfive
    exact (by decide : ¬Odd 0) qfive
  let B := (simple n).filter (fun y => Odd ((y+1).factorization 5))
  have cardEven : Even B.card := by
    apply (Finset.even_sum_iff_even_card_odd (s:=simple n) (fun y : ℕ => (y+1).factorization 5)).mp
    rw [five_accounting h hs four]
    exact forced_even h hs pm pr
  have qb : q∈B := Finset.mem_filter.mpr ⟨qm,qfive⟩
  have positive := Finset.card_pos.mpr ⟨q,qb⟩
  have two : 1<B.card := by have := Nat.even_iff.mp cardEven; omega
  obtain ⟨s,sb,ne⟩ := Finset.exists_mem_ne two q
  obtain ⟨sm,so⟩ := Finset.mem_filter.mp sb
  have sd5 : 5∣s+1 := by
    by_contra fail
    rw [Nat.factorization_eq_zero_of_not_dvd fail] at so
    exact (by decide : ¬Odd 0) so
  have sp : s≠p := fun eq => pn (eq ▸ sd5)
  have s3 : s≠3 := by rintro rfl; omega
  obtain ⟨r3,os⟩ := source_parity h hs pr pp pd sm s3 sp
  have sOdd := Nat.odd_iff.mp ((hP s sm).1.odd_of_ne_two (hP s sm).2)
  have vpos : 0<(s+1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd
    (Nat.succ_ne_zero s) (show 2∣s+1 by omega)
  have even_ge {u v : ℕ} (a : Odd (u+v)) (b : Odd v) (c : 0<u) : 2≤u := by
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := b
    omega
  have ve := even_ge os so vpos
  have fourS : 4∣s+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero s)).mpr ve
  exact ⟨by omega,qfive,s,sm,ne,by omega,so⟩

/-- Every prime-Fermat candidate has at least two distinct simple primes
supplying an odd number of factors of five. One is 19 modulo 120, and the
other is 19 modulo 60. -/
theorem fermat_source_pair {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime) :
    ∃ q∈simple n, q%120=19 ∧ Odd ((q+1).factorization 5) ∧
      6*q∣(2^(2^((padicValNat 2 n).factorization 2))+1)+1 ∧
      ∃ s∈simple n, s≠q ∧ s%60=19 ∧ Odd ((s+1).factorization 5) := by
  let r := (padicValNat 2 n).factorization 2
  let F := 2^(2^r)+1
  obtain ⟨p,q,pp,pr,pf,pd,_,qp,qr,dq,_,qn,_⟩ := EvenFiveCompanion.companion h hs four
  have eq : p=F := (Nat.prime_dvd_prime_iff_eq pp fp).mp pf
  subst p
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  obtain ⟨k,hk⟩ : 2∣2^r := dvd_pow_self 2 (by omega)
  let a := 2^k
  have sq : F=a*a+1 := by dsimp [F,a]; rw [hk,Nat.mul_comm 2 k,pow_mul,pow_two]
  have qm : q∈simple n := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr
    ⟨qp,qn,h.2.ne'⟩⟩,by simp only [Finset.mem_singleton]; omega⟩
  have mod8 : q%8=3 := by
    let : Fact q.Prime := ⟨qp⟩
    have d := ((dvd_mul_left q 6).trans dq)
    rw [sq] at d
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at z
    have square : IsSquare (-2:ZMod q) := ⟨(a:ZMod q),by linear_combination -z⟩
    have b := FiniteField.isSquare_neg_two_iff.mp square
    rw [ZMod.card] at b
    omega
  obtain ⟨cls,odd,other⟩ := two_sources h hs four pr fp pd (mod_five_square sq) qm mod8 qr
  exact ⟨q,qm,cls,odd,dq,other⟩

#print axioms fermat_source_pair
end EvenFiveSource
