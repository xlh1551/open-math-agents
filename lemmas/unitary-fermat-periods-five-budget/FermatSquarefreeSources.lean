import FermatSquarefreeCyclotomic
namespace FermatSquarefree
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def index (n : ℕ) := 2^((padicValNat 2 n).factorization 2)-1

structure Core (n D : ℕ) : Prop where
  odd : Odd D
  square : Squarefree (2^D+1)
  classes : ∀ {q d : ℕ}, 1<d → d∣D → q.Prime → q∣block d →
    q∈simple n ∧ (q%8=1 ∨ (q%120=19 ∧ Odd ((q+1).factorization 5)))
  accounting : n.factorization 5=∑ q∈simple n,(q+1).factorization 5
  even : Even (n.factorization 5)

theorem prime_core {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime) : Core n (index n) := by
  let r := (padicValNat 2 n).factorization 2
  let F := 2^(2^r)+1
  let D := index n
  have not2 := (EvenFiveCompanion.prime_index_filter h hs four fp).1
  change ¬2∣r at not2
  have pos := Nat.two_pow_pos r
  have ko : Odd D := Nat.odd_iff.mpr (by have := dvd_pow_self 2 (show r≠0 by omega); change (2^r-1)%2=1; omega)
  have idF : F+1=2*(2^D+1) := by
    change 2^(2^r)+1+1=2*(2^(2^r-1)+1)
    conv_lhs => lhs; lhs; rw [show 2^r=2^r-1+1 by omega,pow_succ]
    ring
  have cover : 2^D+1∣F+1 := idF ▸ dvd_mul_left _ _
  have sq := (core_successor_squarefree h hs four fp).squarefree_of_dvd cover
  obtain ⟨p,_,pp,pr,pf,pd,_⟩ := EvenFiveCompanion.companion h hs four
  have same : p=F := (Nat.prime_dvd_prime_iff_eq pp fp).mp pf
  subst p
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,_,_,_,_,_,s8⟩ := facts hP (hK5 _) E
  have fm := s2 F fp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  refine ⟨ko,sq,?_,(five_accounting h hs four).symm,?_⟩
  · intro q d high dd qp qb
    have qs := qb.trans (block_dvd (by omega : 0<d))
    have od := ko.of_dvd_nat dd
    have qF := qs.trans ((OddFiveSeeds.odd_divisor_seed (b:=2) ko dd).trans cover)
    have q2 : q≠2 := by rintro rfl; have := dvd_pow_self 2 (by omega : d≠0); omega
    have ord := block_order qp qb dd ko sq
    have q3 : q≠3 := by
      rintro rfl
      have small : orderOf (2:ZMod 3)∣2 := orderOf_dvd_of_pow_eq_one (by decide)
      rw [ord] at small
      have := Nat.le_of_dvd (by decide : 0<2) small
      omega
    let : Fact q.Prime := ⟨qp⟩
    obtain ⟨u,du⟩ := od
    have square : IsSquare (-2:ZMod q) := by
      have eq := (ZMod.natCast_eq_zero_iff _ _).mpr qs
      push_cast at eq
      refine ⟨(2:ZMod q)^(u+1),?_⟩
      rw [←pow_two,←pow_mul,show (u+1)*2=d+1 by omega,pow_succ]
      linear_combination -2*eq
    have mod := FiniteField.isSquare_neg_two_iff.mp square
    rw [ZMod.card] at mod
    have qo := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
    have qm := s1 q qp q2 (by simp only [Finset.mem_singleton]; omega) F fm qF
    refine ⟨qm,?_⟩
    by_cases one : q%8=1
    · exact Or.inl one
    have three : q%8=3 := by omega
    obtain ⟨qres,par⟩ := source_parity h hs pr fp pd qm q3 (by omega)
    have val : (q+1).factorization 2=2 := by
      have a := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=q+1) (k:=2) (Nat.succ_ne_zero q)).mp (by change 4∣q+1; omega)
      have b : ¬3≤(q+1).factorization 2 := fun more => (show ¬8∣q+1 by omega)
        ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr more)
      omega
    rw [val] at par
    have odd : Odd ((q+1).factorization 5) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp par; omega)
    have five : 5∣q+1 := by
      by_contra miss
      rw [Nat.factorization_eq_zero_of_not_dvd miss] at odd
      exact (by decide : ¬Odd 0) odd
    exact Or.inr ⟨by omega,odd⟩
  · by_contra no
    have od := Nat.not_even_iff_odd.mp no
    have th : 3∣1+5^(n.factorization 5) := (show 3∣5+1 by decide).trans
      (by simpa only [one_pow,Nat.add_comm 1] using od.nat_add_dvd_pow_add_pow 5 1)
    exact s8 3 Nat.prime_three (by decide) (by decide) th F fm (by omega)

theorem prime_factor_not_one {x m : ℕ} (pos : x≠0) (big : 1<m) (bad : x%m≠1) :
    ∃ q, q.Prime ∧ q∣x ∧ q%m≠1 := by
  by_contra! none
  apply bad
  have all (y : ℕ) (nz : y≠0) (good : ∀ p, p.Prime → p∣y → p%m=1) : y%m=1 := by
    induction y using induction_on_primes with
    | zero => contradiction
    | one => exact Nat.mod_eq_of_lt big
    | prime_mul p a pp ih =>
      have pmod := good p pp (dvd_mul_right p a)
      have amod := ih (right_ne_zero_of_mul nz) (fun q qp qd => good q qp (qd.trans (dvd_mul_left a p)))
      rw [Nat.mul_mod,pmod,amod,one_mul,Nat.mod_eq_of_lt big]
  exact all x pos none

theorem squarefree_five_source {n D d : ℕ} (C : Core n D) (dd : d∣D) (high : 1<d) (sf : Squarefree d) :
    ∃ q∈simple n, q.Prime ∧ q∣block d ∧ q%120=19 ∧ Odd ((q+1).factorization 5) ∧
      orderOf (2:ZMod q)=2*d := by
  have mod := block_mod_eight d (C.odd.of_dvd_nat dd) sf
  obtain ⟨q,qp,qb,bad⟩ := prime_factor_not_one (by omega : block d≠0) (by decide : 1<8) (by omega : block d%8≠1)
  obtain ⟨qm,one|⟨qr,odd⟩⟩ := C.classes high dd qp qb
  · exact (bad one).elim
  exact ⟨q,qm,qp,qb,qr,odd,block_order qp qb dd C.odd C.square⟩

#print axioms prime_core
#print axioms squarefree_five_source
end FermatSquarefree
