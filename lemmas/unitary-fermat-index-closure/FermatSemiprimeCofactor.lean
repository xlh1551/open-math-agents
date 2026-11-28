import FermatCofactorDichotomy
namespace FermatIndexClosure
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- For a semiprime core the nonresidue witness is an actual simple prime of
n, distinct from the companion and outside both initial prime sources. -/
theorem semiprime_alternative {n u v : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (up : u.Prime) (vp : v.Prime)
    (prod : 2^(2^((padicValNat 2 n).factorization 2))+1 = u*v) :
    let r := (padicValNat 2 n).factorization 2
    ∃ p q K : ℕ, p.Prime ∧ p%24=17 ∧ K.Prime ∧ p*K=2^(2^r)+1 ∧
      q∈simple n ∧ q.Prime ∧ 6*q∣p+1 ∧
      ((q%120=19 ∧ Odd ((q+1).factorization 5) ∧
        ∃ s∈simple n, s≠q ∧ s%60=19 ∧ Odd ((s+1).factorization 5)) ∨
       (∃ l∈simple n, l≠q ∧ l%3=1 ∧ l∣K+1 ∧
         ¬l∣2^(padicValNat 2 n)+1 ∧ ¬l∣5^(n.factorization 5)+1 ∧
         (¬IsSquare (l:ZMod 5) ∨ ¬IsSquare (l:ZMod q)))) := by
  let m := padicValNat 2 n
  let r := m.factorization 2
  obtain ⟨p,q,K,H,pp,pr,split,half,qm,qp,dq,rest⟩ := two_sources_or_nonresidue h hs four
  have eq := split.trans prod
  have pdiv : p∣u*v := ⟨K,eq.symm⟩
  have kp : K.Prime := by
    rcases pp.dvd_mul.mp pdiv with d|d
    · have same := (Nat.prime_dvd_prime_iff_eq pp up).mp d
      rw [←same] at eq
      exact (Nat.eq_of_mul_eq_mul_left pp.pos eq) ▸ vp
    · have same := (Nat.prime_dvd_prime_iff_eq pp vp).mp d
      rw [←same,Nat.mul_comm u p] at eq
      exact (Nat.eq_of_mul_eq_mul_left pp.pos eq) ▸ up
  refine ⟨p,q,K,pp,pr,kp,split,qm,qp,dq,?_⟩
  rcases rest with first|⟨l,lm,l2,odd,char⟩
  · exact Or.inl first
  right
  have lp := Nat.prime_of_mem_primeFactors lm
  have ld := Nat.dvd_of_mem_primeFactors lm
  have edge := ld.trans (show H∣K+1 from half ▸ dvd_mul_left H 2)
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  obtain ⟨t,ht⟩ := dvd_pow_self 2 (show r≠0 by omega)
  have f3 : (2^(2^r)+1)%3=2 := by
    rw [ht,pow_mul]
    simpa [Nat.ModEq] using ((show 2^2 ≡ 1 [MOD 3] by decide).pow t).add_right 1
  have k3 : K%3=1 := by
    change (2^(2^r)+1)%3=2 at f3
    rw [←split,Nat.mul_mod,show p%3=2 by omega] at f3
    omega
  have large := Nat.pow_le_pow_right (by decide : 0<2) high
  have eight : 8∣2^(2^r) := pow_dvd_pow 2 (by omega : 3≤2^r)
  have k8 : K%8=1 := by
    have hh := congrArg (fun x : ℕ => x%8) split
    change (p*K)%8=(2^(2^r)+1)%8 at hh
    rw [Nat.mul_mod,show p%8=1 by omega,one_mul,Nat.mod_mod] at hh
    omega
  have core : 2^(2^r)+1∣2^m+1 := by
    have ro := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two mp.ne' (even_iff_two_dvd.mp ev))
    have dv := ro.nat_add_dvd_pow_add_pow (2^(2^r)) 1
    rwa [one_pow,←pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at dv
  have kseed := (show K∣2^(2^r)+1 from split ▸ dvd_mul_left K p).trans core
  have pseed := (show p∣2^(2^r)+1 from split ▸ dvd_mul_right p K).trans core
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,s4,_,_,_,s8⟩ := facts hP (hK5 _) E
  have km := s2 K kp (by omega) (by simp only [Finset.mem_singleton]; omega) kseed
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pseed
  have par := (candidate h hs four).parity km k3
  rw [valuation (x:=K+1) (a:=1) Nat.prime_two (Nat.succ_ne_zero K) (by change 2∣K+1; omega)
    (by change ¬4∣K+1; omega)] at par
  have hn : H≠0 := by omega
  have val : (K+1).factorization 5=H.factorization 5 := by
    rw [half,Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣2),zero_add]
  have l5 : l≠5 := by
    rintro rfl
    rw [val] at par
    obtain ⟨a,ha⟩ := par
    obtain ⟨b,hb⟩ := odd
    omega
  have not5 : l∉({5}:Finset ℕ) := by simpa using l5
  have sm := s1 l lp l2 not5 K km edge
  have nbin : ¬l∣2^m+1 := fun hit => s4 l lp l2 not5 hit K km edge
  have red : l%3=1 := by
    have n3 : ¬3∣l := fun d => (by omega : ¬3∣K+1) (d.trans edge)
    by_contra! no
    exact nbin ((hits.mpr ((candidate h hs four).exceptional sm (by omega))).trans core)
  have diff : l≠q := by
    rintro rfl
    have same := s3  l lp l2 not5 p pm K km ((dvd_mul_left l 6).trans dq) edge
    omega
  exact ⟨l,sm,diff,red,edge,nbin,fun dv => s8 l lp l2 not5 (by simpa only [Nat.add_comm 1] using dv) K km edge,char⟩

#print axioms semiprime_alternative
end FermatIndexClosure
