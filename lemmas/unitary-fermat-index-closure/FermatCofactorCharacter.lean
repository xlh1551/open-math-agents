import FermatIndexClosure
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
namespace FermatIndexClosure
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- For a prime q = 7 modulo 12 dividing p+1, let K be the
cofactor F/p of a Fermat number F. The square class of (K+1)/2
modulo q is determined by q modulo 8. -/
theorem square_class {p q K H a : ℕ} (qp : q.Prime) (qr : q%12=7)
    (divis : q∣p+1) (split : p*K=a^2+1) (half : K+1=2*H) (unit : ¬q∣a) :
    IsSquare (H:ZMod q) ↔ q%8=3 := by
  let : Fact q.Prime := ⟨qp⟩
  have p0 := (ZMod.natCast_eq_zero_iff _ _).mpr divis
  push_cast at p0
  have pe : (p:ZMod q)= -1 := by linear_combination p0
  have se := congrArg (fun t : ℕ => (t:ZMod q)) split
  have he := congrArg (fun t : ℕ => (t:ZMod q)) half
  push_cast at se he
  rw [pe] at se
  have val : (-2:ZMod q)*(H:ZMod q)=(a:ZMod q)^2 := by linear_combination he + se
  have an : (a:ZMod q)≠0 := fun eq => unit ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  have nz : (-2:ZMod q)*(H:ZMod q)≠0 := val ▸ pow_ne_zero _ an
  have both : IsSquare ((-2:ZMod q)*(H:ZMod q)) := (isSquare_iff_exists_sq _).mpr ⟨_,val⟩
  have n1 := left_ne_zero_of_mul nz
  have n2 := right_ne_zero_of_mul nz
  have same : IsSquare (H:ZMod q) ↔ IsSquare (-2:ZMod q) := by
    constructor
    · intro sq
      simpa only [mul_div_cancel_right₀ _ n2] using both.div sq
    · intro sq
      have num : IsSquare ((H:ZMod q)*(-2:ZMod q)) := by simpa only [mul_comm (H:ZMod q) (-2:ZMod q)] using both
      simpa only [mul_div_cancel_right₀ _ n1] using num.div sq
  rw [same,FiniteField.isSquare_neg_two_iff,ZMod.card]
  omega

/-- A nonsquare residue admits a prime nonsquare factor to odd multiplicity. -/
theorem odd_nonsquare_factor {H q : ℕ} (nz : H≠0) (bad : ¬IsSquare (H:ZMod q)) :
    ∃ l∈H.primeFactors, Odd (H.factorization l) ∧ ¬IsSquare (l:ZMod q) := by
  classical
  by_contra! none
  apply bad
  have eq := congrArg (fun x : ℕ => (x:ZMod q)) (Nat.prod_primeFactors_pow_factorization nz)
  push_cast at eq
  rw [eq]
  apply Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) IsSquare.one
  intro l hl
  rcases Nat.even_or_odd (H.factorization l) with ev|od
  · exact ev.isSquare_pow _
  · exact (none l hl od).pow _

/-- With arbitrary prime or composite core, either a companion supplies
an odd number of fives, or an odd prime of odd multiplicity in half the
successor of the cofactor is a quadratic nonresidue modulo the companion. -/
theorem cofactor_alternative {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    let r := (padicValNat 2 n).factorization 2
    ∃ p q K H : ℕ, p.Prime ∧ p%24=17 ∧ p∣2^(padicValNat 2 n)+1 ∧ p*K=2^(2^r)+1 ∧ K+1=2*H ∧ H%4=1 ∧
      q∈simple n ∧ q.Prime ∧ 6*q∣p+1 ∧
      ((q%120=19 ∧ Odd ((q+1).factorization 5) ∧ IsSquare (H:ZMod q)) ∨
       (q%24=7 ∧ ∃ l∈H.primeFactors, l≠2 ∧ Odd (H.factorization l) ∧ ¬IsSquare (l:ZMod q))) := by
  let r := (padicValNat 2 n).factorization 2
  obtain ⟨p,q,pp,pr,pf,pd,_,qp,qr,dq,_,qn,_⟩ := EvenFiveCompanion.companion h hs four
  obtain ⟨K,split⟩ := pf
  change 2^(2^r)+1=p*K at split
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  have large := Nat.pow_le_pow_right (by decide : 0<2) high
  have ev : 2∣2^r := dvd_pow_self 2 (by omega)
  obtain ⟨t,te⟩ := ev
  let a := 2^t
  have sq : 2^(2^r)=a^2 := by rw [te,Nat.mul_comm 2 t,pow_mul]
  have eight : 8∣2^(2^r) := pow_dvd_pow 2 (by omega : 3≤2^r)
  have kmod : K%8=1 := by
    have v := congrArg (fun x : ℕ => x%8) split
    change (2^(2^r)+1)%8=(p*K)%8 at v
    rw [Nat.mul_mod,show p%8=1 by omega,one_mul,Nat.mod_mod] at v
    omega
  let H := (K+1)/2
  have half : K+1=2*H := by dsimp [H]; omega
  have Hmod : H%4=1 := by omega
  have qm : q∈simple n := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by omega,Nat.mem_primeFactors.mpr ⟨qp,qn,h.2.ne'⟩⟩,by simp only [Finset.mem_singleton]; omega⟩
  have non : ¬q∣a := fun d => (by omega : q≠2) ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow d))
  have cls := square_class qp qr ((dvd_mul_left q 6).trans dq) (split.symm.trans (congrArg (·+1) sq)) half non
  refine ⟨p,q,K,H,pp,pr,pd,split.symm,half,Hmod,qm,qp,dq,?_⟩
  by_cases three : q%8=3
  · left
    have par := (candidate h hs four).parity qm (by omega)
    rw [valuation (x:=q+1) (a:=2) Nat.prime_two (Nat.succ_ne_zero q) (by change 4∣q+1; omega) (by change ¬8∣q+1; omega)] at par
    have odd : Odd ((q+1).factorization 5) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp par; omega)
    have five : 5∣q+1 := by
      by_contra miss
      rw [Nat.factorization_eq_zero_of_not_dvd miss] at odd
      exact (by decide : ¬ Odd 0) odd
    exact ⟨by omega,odd,cls.mpr three⟩
  · right
    obtain ⟨l,mem,odd,ns⟩ := odd_nonsquare_factor (by omega : H≠0) (fun eq => three (cls.mp eq))
    have d := Nat.dvd_of_mem_primeFactors mem
    exact ⟨by omega,l,mem,by rintro rfl; omega,odd,ns⟩

#print axioms square_class
#print axioms odd_nonsquare_factor
#print axioms cofactor_alternative
end FermatIndexClosure
