import EvenFiveSourceBalance
namespace FermatIndexClosure
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- r modular squarings compute the double power without expanding it. -/
def residue (p : ℕ) : ℕ → ℕ
  | 0 => 2%p
  | r+1 => let a := residue p r; a*a%p

theorem residue_eq (p r : ℕ) : residue p r=2^(2^r)%p := by
  induction r with
  | zero => simp [residue]
  | succ r ih =>
    simp only [residue,ih,Nat.mod_mul_mod,Nat.mul_mod_mod]
    rw [pow_succ (2:ℕ) r, pow_mul, pow_two]

theorem hits {p r : ℕ} : p∣2^(2^r)+1 ↔ p∣residue p r+1 := by
  rw [residue_eq, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]

/-- Every prime divisor of a Fermat number is 1 modulo the full binary order. -/
theorem factor_order {q r : ℕ} (qp : q.Prime) (hit : q∣2^(2^r)+1) :
    2^(r+1)∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have q2 : q≠2 := by
    rintro rfl
    have d := dvd_pow_self 2 (show 2^r≠0 by positivity)
    omega
  have nz : (2:ZMod q)≠0 := by
    change ¬((2:ℕ):ZMod q)=0
    rw [ZMod.natCast_eq_zero_iff]
    exact fun dv => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp dv)
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at v
  have neg : (2:ZMod q)^(2^r) = -1 := by linear_combination v
  have ord : orderOf ((2:ZMod q)^(2^r))=2*1 := by
    rw [neg]; simp [orderOf_neg_one,ringChar.eq (ZMod q) q,q2]
  have full := EvenFiveOrders.lift_order (2:ZMod q) r 1 ord
  simpa [full] using ZMod.orderOf_dvd_card_sub_one nz

/-- A small enough divisor is automatically prime because its least prime
factor must itself carry the whole binary order. -/
theorem prime_of_hit {p r : ℕ} (big : 1<p) (small : p<(2^(r+1)+1)^2)
    (hit : p∣residue p r+1) : p.Prime := by
  by_contra comp
  have qp := Nat.minFac_prime big.ne'
  have dv := factor_order qp ((Nat.minFac_dvd p).trans (hits.mpr hit))
  have lo := Nat.le_of_dvd (show 0<p.minFac-1 by have := qp.two_le; omega) dv
  have sq := Nat.minFac_sq_le_self (by omega) comp
  have := Nat.pow_le_pow_left (show 2^(r+1)+1≤p.minFac by omega) 2
  omega

/-- Conditions obeyed by all simple prime divisors, with the actual core
index fixed and no condition on whether the core is prime. -/
structure Rules (r : ℕ) (S : Finset ℕ) : Prop where
  root : ∀ p, p.Prime → p≠2 → p≠5 → p∣residue p r+1 → p∈S
  child : ∀ {p q}, p∈S → q.Prime → q≠2 → q≠5 → q∣p+1 → q∈S
  noSquare : ∀ {p q}, p∈S → q.Prime → q≠2 → q≠5 → ¬q*q∣p+1
  exceptional : ∀ {p}, p∈S → p%3=2 → p∣residue p r+1
  parity : ∀ {p}, p∈S → p%3=1 → Odd ((p+1).factorization 2+(p+1).factorization 5)

theorem candidate {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    Rules ((padicValNat 2 n).factorization 2) (simple n) := by
  obtain ⟨ep,_,epp,er,ef,ed,_⟩ := EvenFiveCompanion.companion h hs four
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,_,_,s6,_⟩ := facts hP (hK5 _) E
  have em := s2 ep epp (by omega) (by simp only [Finset.mem_singleton]; omega) ed
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have odd := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two mp.ne' (even_iff_two_dvd.mp ev))
  have div := odd.nat_add_dvd_pow_add_pow (2^(2^((padicValNat 2 n).factorization 2))) 1
  rw [one_pow,←pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at div
  constructor
  · intro p pp two five d
    exact s2 p pp two (by simpa using five) ((hits.mpr d).trans div)
  · intro p q pm qp two five edge
    exact s1 q qp two (by simpa using five) p pm edge
  · intro p q pm qp two five
    exact s6 q qp two (by simpa using five) p pm
  · intro p pm red
    have eq := s3 3 Nat.prime_three (by decide) (by decide) p pm ep em (by omega) (by omega)
    exact hits.mp (eq ▸ ef)
  · intro p pm red
    exact (source_parity h hs er epp ed pm (by omega) (by omega)).2

theorem valuation {q x a : ℕ} (qp : q.Prime) (pos : x≠0) (low : q^a∣x) (hi : ¬q^(a+1)∣x) :
    x.factorization q=a := by
  have l := (qp.pow_dvd_iff_le_factorization pos).mp low
  have u := mt (qp.pow_dvd_iff_le_factorization pos).mpr hi
  omega

#print axioms residue_eq
#print axioms factor_order
#print axioms prime_of_hit
#print axioms candidate
end FermatIndexClosure
