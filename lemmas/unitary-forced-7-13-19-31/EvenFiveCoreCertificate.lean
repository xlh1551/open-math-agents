import EvenFiveFermatIndex
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- A descending chain of simple prime components which would supply 3. -/
inductive ThreeChain : ℕ → Prop where
  | endAt {p : ℕ} (res : p%3=2) : ThreeChain p
  | fromNext {p q : ℕ} (qp : q.Prime) (q2 : q≠2) (q5 : q≠5) (small : q<p)
      (edge : q∣p+1) (tail : ThreeChain q) : ThreeChain p

private theorem chain_contradiction {P : Finset ℕ} {p a : ℕ}
    (closed : ∀ q, q.Prime → q≠2 → q≠5 → ∀ y∈P, q∣y+1 → q∈P)
    (only : ∀ y∈P, y%3=2 → y=p) (chain : ThreeChain a) (mem : a∈P) (lt : a<p) : False := by
  induction chain with
  | endAt res => exact lt.ne (only _ mem res)
  | fromNext qp q2 q5 small edge tail ih =>
    exact ih (closed _ qp q2 q5 _ mem edge) (small.trans lt)

/-- A finite obstruction using an odd prime q dividing 2^s+1, where
s divides 2^j−1. The proof uses only single-exponential certificates. -/
theorem obstruction {n j q s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (qp : q.Prime) (q2 : q≠2) (q5 : q≠5) (chain : ThreeChain q)
    (dv : q∣2^s+1) (sj : s∣2^j-1) (jr : j∣(padicValNat 2 n).factorization 2) :
    ¬(2^(2^((padicValNat 2 n).factorization 2))+1).Prime := by
  let r := (padicValNat 2 n).factorization 2
  let F := 2^(2^r)+1
  change ¬F.Prime
  intro fp
  obtain ⟨p,_,pp,modp,core,seed,_⟩ := companion h hs four
  have eq := (Nat.prime_dvd_prime_iff_eq pp fp).mp core
  subst p
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,_⟩ := facts hP (hK5 _) E
  have fm := s2 F fp (by omega) (by simp only [Finset.mem_singleton]; omega) seed
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high : 2≤r := (Nat.prime_two.pow_dvd_iff_le_factorization mp.ne').mp four
  have sr := sj.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 jr)
  obtain ⟨k,hk⟩ := sr
  have even : 2∣2^r := dvd_pow_self 2 (by omega)
  have pos := Nat.two_pow_pos r
  have odd := Nat.odd_iff.mpr (show (2^r-1)%2=1 by omega)
  have ko := odd.of_dvd_nat (show k∣2^r-1 from ⟨s,hk.trans (Nat.mul_comm _ _)⟩)
  have sd := ko.nat_add_dvd_pow_add_pow (2^s) 1
  rw [one_pow,←pow_mul,←hk] at sd
  have big : q∣F+1 := by
    have id : F+1=2*(2^(2^r-1)+1) := by
      dsimp [F]
      conv_lhs => lhs; lhs; rw [show 2^r=2^r-1+1 by omega,pow_succ]
      ring
    rw [id]
    exact (dv.trans sd).mul_left _
  have qm := s1 q qp q2 (by simpa using q5) F fm big
  have lt : q<F := by
    obtain ⟨a,fa⟩ := big
    have two : 2≤a := by
      have qo := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
      by_contra! bad
      have fpos := fp.two_le
      rcases (show a=0 ∨ a=1 by omega) with h0|h1
      · rw [h0,mul_zero] at fa; omega
      · rw [h1,mul_one] at fa; omega
    have qpos := qp.two_le
    nlinarith
  apply chain_contradiction (p:=F) (a:=q) _ _ chain qm lt
  · intro u up u2 u5 y ym edge
    exact s1 u up u2 (by simpa using u5) y ym edge
  · intro y ym yr
    exact s3 3 Nat.prime_three (by decide) (by decide) y ym F fm (by omega) (by omega)

#print axioms obstruction
end EvenFiveCompanion
