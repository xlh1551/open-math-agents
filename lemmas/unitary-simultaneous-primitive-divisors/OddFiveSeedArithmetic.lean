import OddFiveSeedBalance
namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)

private theorem frobenius {p : ℕ} (hp : p.Prime) (x : ZMod p) : x^p=x := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h : x=0
  · simp [h,hp.ne_zero]
  have u := pow_card_eq_one (x:=Units.mk0 x h)
  have hh := congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) u
  have flt : x^(p-1)=1 := by simpa [ZMod.card_units_eq_totient,Nat.totient_prime hp] using hh
  calc x^p = x^((p-1)+1) := by rw [Nat.sub_add_cancel hp.one_lt.le]
       _ = x := by rw [pow_succ,flt,one_mul]

/-- An odd exponent is coprime to a squarefree binomial seed. -/
theorem exponent_coprime {b u : ℕ} (odd : Odd u) (sq : Squarefree (b^u+1)) :
    u.Coprime (b^u+1) := by
  apply Nat.coprime_of_dvd
  intro p pp pu ps
  have po := odd.of_dvd_nat pu
  obtain ⟨k,hk⟩ := pu
  let A := b^k
  have he : b^u=A^p := by dsimp [A]; rw [hk,Nat.mul_comm p k,pow_mul]
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr ps
  rw [he] at hz
  push_cast at hz
  rw [frobenius pp] at hz
  have pa : p ∣ A+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  obtain ⟨Q,H,M⟩ := exists_quot_mod (z:=A) po
  have MM : Q ≡ p [MOD p] := Nat.ModEq.of_dvd pa M
  have pq : p ∣ Q := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using MM)
  apply Nat.squarefree_iff_prime_squarefree.mp sq p pp
  rw [he,Nat.add_comm (A^p) 1,H]
  exact Nat.mul_dvd_mul pa pq

theorem odd_prime_factor {x : ℕ} (large : 2<x) (sq : Squarefree x) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣x := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd x with ⟨k,hk⟩|⟨p,pp,px,po⟩
  · have k2 : 2≤k := by
      by_contra! small
      interval_cases k <;> simp_all
    exact (Nat.squarefree_iff_prime_squarefree.mp sq 2 Nat.prime_two
      (hk ▸ (show 2^2∣2^k from pow_dvd_pow 2 k2))).elim
  · exact ⟨p,pp,fun eq => by subst p; exact (by decide : ¬Odd 2) po,px⟩

theorem odd_divisor_seed {b u d : ℕ} (hu : Odd u) (hd : d ∣ u) :
    b^d+1 ∣ b^u+1 := by
  obtain ⟨k,hk⟩ := hd
  have ok := hu.of_dvd_nat (show k∣u from ⟨d,hk.trans (Nat.mul_comm _ _)⟩)
  have h := ok.nat_add_dvd_pow_add_pow (b^d) 1
  rwa [one_pow,← pow_mul,← hk] at h

/-- Both seed integers are coprime to their own exponents and to one another. -/
theorem seed_coprimality {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5)) :
    ∃ t : ℕ, padicValNat 2 n=2*t ∧ Odd t ∧ ¬5∣t ∧
      t.Coprime (4^t+1) ∧ (n.factorization 5).Coprime (5^(n.factorization 5)+1) ∧
      (4^t+1).Coprime (5^(n.factorization 5)+1) := by
  obtain ⟨t,hm,ho,h5,sq⟩ := joint_squarefree h hs he
  refine ⟨t,hm,ho,h5,exponent_coprime ho (sq.squarefree_of_dvd (dvd_mul_right _ _)),
    exponent_coprime he (sq.squarefree_of_dvd (dvd_mul_left _ _)), ?_⟩
  apply Nat.coprime_of_dvd
  intro p pp h1 h2
  exact Nat.squarefree_iff_prime_squarefree.mp sq p pp (Nat.mul_dvd_mul h1 h2)

#print axioms exponent_coprime
#print axioms seed_coprimality
end OddFiveSeeds
