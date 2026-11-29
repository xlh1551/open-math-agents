import EvenFiveSuccessorFactors
namespace EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem core_successor_squarefree {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime) :
    let r := (padicValNat 2 n).factorization 2
    Squarefree ((2^(2^r)+1)+1) := by
  let r := (padicValNat 2 n).factorization 2
  let F := 2^(2^r)+1
  obtain ⟨p,_,pp,pr,pf,pd,_⟩ := EvenFiveCompanion.companion h hs four
  have same : p=F := (Nat.prime_dvd_prime_iff_eq pp fp).mp pf
  subst p
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,s2,_,_,_,s6,_⟩ := facts hP (hK5 _) E
  have fm := s2 F fp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro s sp dv
  change s*s∣F+1 at dv
  by_cases two : s=2
  · subst s; omega
  by_cases five : s=5
  · subst s
    obtain ⟨k,hk⟩ := (show 4∣2^r from pow_dvd_pow 2 high)
    dsimp [F] at dv
    rw [hk,pow_mul] at dv
    have v := ((show 2^4 ≡ 1 [MOD 5] by decide).pow k).add_right 2
    simp only [one_pow,Nat.ModEq] at v
    omega
  exact s6 s sp two (by simpa using five) F fm dv

theorem order_at_prime_index {s l : ℕ} (sp : s.Prime) (lp : l.Prime)
    (s2 : s≠2) (s3 : s≠3) (lo : Odd l) (dv : s∣2^l+1) :
    orderOf (2:ZMod s)=2*l := by
  let : Fact s.Prime := ⟨sp⟩
  let : Fact l.Prime := ⟨lp⟩
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have pow : (-2:ZMod s)^l=1 := by rw [lo.neg_pow]; linear_combination -z
  have ne : (-2:ZMod s)≠1 := by
    intro eq
    have t : ((3:ℕ):ZMod s)=0 := by push_cast; linear_combination -eq
    exact s3 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff _ _).mp t))
  have ord := orderOf_eq_prime pow ne
  have sign : orderOf (-1:ZMod s)=2 := by simp [orderOf_neg_one,ringChar.eq (ZMod s) s,s2]
  have cop : (orderOf (-1:ZMod s)).Coprime (orderOf (-2:ZMod s)) := by
    rw [sign,ord]; exact Nat.coprime_two_left.mpr lo
  have prod := (Commute.all (-1:ZMod s) (-2)).orderOf_mul_eq_mul_orderOf_of_coprime cop
  simpa only [neg_mul_neg,one_mul,sign,ord] using prod

/-- For every prime dividing the companion Mersenne number, two different
primes of the Fermat successor have the same prescribed order. -/
theorem two_per_prime {n l : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime)
    (lp : l.Prime) (hd : l∣2^((padicValNat 2 n).factorization 2)-1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣2^l+1 ∧ q∣2^l+1 ∧
      orderOf (2:ZMod p)=2*l ∧ orderOf (2:ZMod q)=2*l := by
  let r := (padicValNat 2 n).factorization 2
  let F := 2^(2^r)+1
  let K := 2^r-1
  let C := (2^l+1)/3
  have comp : ¬C.Prime := composite_quotient h hs four fp hd lp.one_lt
  have dm := mersenne_divisors h hs four fp hd
  have lo := Nat.odd_iff.mpr (show l%2=1 by omega)
  have td := (show 3∣2+1 by decide).trans (by simpa only [one_pow] using lo.nat_add_dvd_pow_add_pow 2 1)
  have idC : 2^l+1=3*C := by dsimp [C]; omega
  have lower := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤l by have := lp.two_le; omega)
  have cp : 1<C := by omega
  have pos := Nat.two_pow_pos r
  have rp : 0<r := by
    have := (EvenFiveCompanion.prime_index_filter h hs four fp).1
    change ¬2∣r at this
    omega
  have ko : Odd K := Nat.odd_iff.mpr (by have := dvd_pow_self 2 rp.ne'; dsimp [K]; omega)
  have base := OddFiveSeeds.odd_divisor_seed (b:=2) ko (show l∣K from hd)
  have idF : F+1=2*(2^K+1) := by
    dsimp [F,K]
    conv_lhs => lhs; lhs; rw [show 2^r=2^r-1+1 by omega,pow_succ]
    ring
  have Cseed : C∣2^l+1 := idC ▸ dvd_mul_left C 3
  have sq := (core_successor_squarefree h hs four fp).squarefree_of_dvd
    ((Cseed.trans base).trans (show 2^K+1∣F+1 from idF ▸ dvd_mul_left _ _))
  obtain ⟨p,pp,pC⟩ := Nat.exists_prime_and_dvd cp.ne'
  obtain ⟨a,ha⟩ := pC
  have ap : 1<a := by
    by_contra! bad
    rcases (show a=0 ∨ a=1 by omega) with u|u
    · rw [u,mul_zero] at ha; omega
    · rw [u,mul_one] at ha; exact comp (ha ▸ pp)
  obtain ⟨q,qp,qa⟩ := Nat.exists_prime_and_dvd ap.ne'
  have qC := qa.trans (show a∣C from ⟨p,ha.trans (Nat.mul_comm _ _)⟩)
  have pC : p∣C := ⟨a,ha⟩
  have distinct : p≠q := by
    rintro rfl
    exact (Nat.squarefree_iff_prime_squarefree.mp sq p pp) (ha ▸ Nat.mul_dvd_mul_left p qa)
  have md9 : 2^l%9=2^(l%6)%9 := by
    conv_lhs => rw [←Nat.mod_add_div l 6,pow_add,pow_mul]
    simp [Nat.mul_mod,Nat.pow_mod]
  rw [dm] at md9
  change 2^l%9=2 at md9
  have order {s : ℕ} (sp : s.Prime) (sc : s∣C) : orderOf (2:ZMod s)=2*l := by
    have s2 : s≠2 := by
      rintro rfl
      have := sc.trans Cseed
      have even := dvd_pow_self 2 lp.ne_zero
      omega
    have s3 : s≠3 := by rintro rfl; omega
    exact order_at_prime_index sp lp s2 s3 lo (sc.trans Cseed)
  exact ⟨p,q,pp,qp,distinct,pC.trans Cseed,qC.trans Cseed,order pp pC,order qp qC⟩

#print axioms core_successor_squarefree
#print axioms two_per_prime
end EvenFiveSource
