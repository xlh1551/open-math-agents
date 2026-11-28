import EvenFiveCoreCertificate
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- Indices whose successor constraints force a composite Fermat core in a
unitary perfect candidate. Each entry excludes every multiple of that index. -/
def blockedIndices : Finset ℕ := {2,3,11,23,29,35,113,155}

theorem composite_core {n j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (mem : j∈blockedIndices) (jr : j∣(padicValNat 2 n).factorization 2) :
    ¬(2^(2^((padicValNat 2 n).factorization 2))+1).Prime := by
  simp only [blockedIndices,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun prime => (prime_index_filter h hs four prime).1 jr
  · exact fun prime => (prime_index_filter h hs four prime).2 jr
  · exact obstruction (q:=179) (s:=89) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.endAt (by decide)) (by decide +kernel) (by decide +kernel) jr
  · exact obstruction (q:=283) (s:=47) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.fromNext (q:=71) (by norm_num) (by decide) (by decide) (by decide) (by decide) (ThreeChain.endAt (by decide))) (by decide +kernel) (by decide +kernel) jr
  · exact obstruction (q:=467) (s:=233) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.endAt (by decide)) (by decide +kernel) (by decide +kernel) jr
  · exact obstruction (q:=17609) (s:=2201) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.endAt (by decide)) (by decide +kernel) (by decide +kernel) jr
  · exact obstruction (q:=20347) (s:=3391) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.fromNext (q:=5087) (by norm_num) (by decide) (by decide) (by decide) (by decide) (ThreeChain.endAt (by decide))) (by decide +kernel) (by decide +kernel) jr
  · exact obstruction (q:=64067) (s:=311) h hs four (by norm_num) (by decide) (by decide)
      (ThreeChain.endAt (by decide)) (by decide +kernel) (by decide +kernel) jr

private theorem fermat_order {p r : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣2^(2^r)+1) :
    orderOf (2:ZMod p)=2^(r+1) := by
  let : Fact p.Prime := ⟨pp⟩
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at v
  have neg : (2:ZMod p)^(2^r) = -1 := by linear_combination v
  have ord : orderOf ((2:ZMod p)^(2^r))=2*1 := by
    rw [neg]; simp [orderOf_neg_one,ringChar.eq (ZMod p) p,p2]
  simpa using EvenFiveOrders.lift_order (2:ZMod p) r 1 ord

/-- Both core primes have the full prescribed binary order, including on
pure-power exponent pairs with any of the excluded divisors of the index. -/
theorem two_core_primes {n j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (mem : j∈blockedIndices) (jr : j∣(padicValNat 2 n).factorization 2) :
    let r := (padicValNat 2 n).factorization 2
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%24=17 ∧ p∣2^(2^r)+1 ∧ q∣2^(2^r)+1 ∧
      orderOf (2:ZMod p)=2^(r+1) ∧ orderOf (2:ZMod q)=2^(r+1) := by
  let r := (padicValNat 2 n).factorization 2
  let F := 2^(2^r)+1
  obtain ⟨p,_,pp,pr,pf,pd,_⟩ := companion h hs four
  have np := composite_core h hs four mem jr
  obtain ⟨b,hb⟩ := (show p∣F from pf)
  have high : 1<b := by
    have pos : 0<F := Nat.succ_pos _
    by_contra! bad
    by_contra! bad
    rcases (show b=0 ∨ b=1 by omega) with h0|h1
    · rw [h0,mul_zero] at hb; omega
    · rw [h1,mul_one] at hb
      apply np
      change F.Prime
      rwa [hb]
  obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd high.ne'
  have qf : q∣F := qd.trans ⟨p,hb.trans (Nat.mul_comm _ _)⟩
  have q2 : q≠2 := by
    rintro rfl
    have even := dvd_pow_self 2 (by positivity : 2^r≠0)
    change 2∣2^(2^r)+1 at qf
    omega
  refine ⟨p,q,pp,qp,?_,pr,pf,qf,fermat_order pp (by omega) pf,fermat_order qp q2 qf⟩
  rintro rfl
  have square : p*p∣F := hb ▸ Nat.mul_dvd_mul_left p qd
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,_,_,s5,_⟩ := facts hP (hK5 _) E
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have odd := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two mp.ne' (even_iff_two_dvd.mp ev))
  have div := odd.nat_add_dvd_pow_add_pow (2^(2^r)) 1
  rw [one_pow,←pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at div
  exact s5 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) (square.trans div)

#print axioms composite_core
#print axioms two_core_primes
end EvenFiveCompanion
