import FiveWeightCertificates

namespace FermatSuccessor

inductive WeightEvidence where
  | factor (d : ℕ)
  | fermat
  | oddPeriod (shift : ℕ)
  | halfPeriod (k shift : ℕ)
  | seedCollision
  deriving Inhabited

def checkWeight (a : ℕ) (cert : WeightEvidence) : Bool :=
  let s := exceptionalPrime a
  match cert with
  | .factor d => decide (d∣s ∧ 2≤d ∧ d<s)
  | .fermat => decide (modPower s 2 (s-1)%s ≠ 1%s)
  | .oddPeriod t =>
    let L := (s-1)/2^t
    decide (L%2=1 ∧ modPower s 5 L=1)
  | .halfPeriod k t =>
    let L := (s-1)/2^t
    decide ((k=3 ∨ k=4) ∧ L%2=1 ∧ modPower s 5 (L*2^k)=s-1)
  | .seedCollision => decide (s=1249 ∨ s=31249)

private theorem forced_residue {s e L k : ℕ} (sp : s.Prime) (s2 : s≠2) (odd : Odd L)
    (seed : (5:ZMod s)^e= -1) (mid : (5:ZMod s)^(L*2^k)= -1) :
    e%(2^(k+1))=2^k := by
  let y := (5:ZMod s)^L
  have different : (-1:ZMod s)≠1 := by
    intro eq
    have z : ((2:ℕ):ZMod s)=0 := by push_cast; linear_combination -eq
    exact s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp z))
  have ym : y^(2^k)= -1 := by simpa [y,pow_mul] using mid
  have yr : y^e= -1 := by
    dsimp [y]; rw [←pow_mul,Nat.mul_comm,pow_mul,seed,odd.neg_pow,one_pow]
  have ord : orderOf y=2^(k+1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · rw [pow_succ,pow_mul,ym]; ring
    · intro p pp pd
      have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow pd)
      subst p
      simpa only [pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),ym] using different
  have pos : 0<orderOf y := by rw [ord]; positivity
  have same := (orderOf_pos_iff.mp pos).pow_eq_pow_iff_modEq.mp (yr.trans ym.symm)
  change e%orderOf y=2^k%orderOf y at same
  rw [ord,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : k<k+1))] at same
  exact same

/-- Each accepted entry rules out one exponent for every candidate n. -/
theorem checkWeight_sound {a : ℕ} {cert : WeightEvidence} (valid : checkWeight a cert=true)
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (sp : (exceptionalPrime a).Prime) : ¬exceptionalPrime a∣5^(n.factorization 5)+1 := by
  let s := exceptionalPrime a
  let e := n.factorization 5
  intro dvd
  have ge := sp.two_le
  change 2≤2*5^a-1 at ge
  have s2 : s≠2 := by dsimp [s,exceptionalPrime]; omega
  have pos := sp.pos
  let : Fact s.Prime := ⟨sp⟩
  have neg : (5:ZMod s)^e= -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  cases cert with
  | factor d =>
    obtain ⟨hd,hlo,hhi⟩ := of_decide_eq_true valid
    exact Nat.not_prime_of_dvd_of_lt hd hlo hhi sp
  | fermat =>
    have nonzero : (2:ZMod s)≠0 := by
      intro z
      exact s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 s).mp (by simpa using z)))
    have eq := (modPower_cast s 2 (s-1)).trans (ZMod.pow_card_sub_one_eq_one nonzero)
    exact (of_decide_eq_true valid) ((ZMod.natCast_eq_natCast_iff' _ 1 _).mp (by simpa using eq))
  | oddPeriod t =>
    obtain ⟨ho,eval⟩ := of_decide_eq_true valid
    let L := (s-1)/2^t
    have odd : Odd L := Nat.odd_iff.mpr ho
    have good : (5:ZMod s)^L=1 := by
      simpa only [show modPower s 5 L=1 from eval,Nat.cast_one,Nat.cast_ofNat] using (modPower_cast s 5 L).symm
    have eq : (-1:ZMod s)=1 := by
      calc _ = ((5:ZMod s)^e)^L := by rw [neg,odd.neg_pow,one_pow]
           _ = ((5:ZMod s)^L)^e := by rw [←pow_mul,Nat.mul_comm,pow_mul]
           _ = _ := by rw [good,one_pow]
    have z : ((2:ℕ):ZMod s)=0 := by push_cast; linear_combination -eq
    exact s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp z))
  | halfPeriod k t =>
    obtain ⟨hk,ho,eval⟩ := of_decide_eq_true valid
    let L := (s-1)/2^t
    have mid : (5:ZMod s)^(L*2^k)= -1 := by
      have value := (modPower_cast s 5 (L*2^k)).symm
      rw [show modPower s 5 (L*2^k)=s-1 from eval,Nat.cast_sub (by exact pos : 1≤s)] at value
      simpa using value
    have r := forced_residue sp s2 (Nat.odd_iff.mpr ho) neg mid
    have no := no_eight_sixteen h hs four
    rcases hk with rfl|rfl
    · exact no.1 r
    · exact no.2 r
  | seedCollision =>
    rcases of_decide_eq_true valid with eq|eq
    · exact (exclude_two_terminals h hs four).1 (eq ▸ dvd)
    · exact (exclude_two_terminals h hs four).2 (eq ▸ dvd)

end FermatSuccessor
