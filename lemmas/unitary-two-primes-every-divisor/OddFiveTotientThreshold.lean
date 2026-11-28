import OddFiveDoublePrimitive
namespace OddFiveSeeds

/-- An odd composite index with two distinct prime factors has totient ≥8. -/
theorem totient_large_or_prime_power {d : ℕ} (hd : 5≤d) (odd : Odd d) :
    8≤d.totient ∨ IsPrimePow d := by
  let p := d.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p∣d := Nat.minFac_dvd d
  by_cases only : ∀ q : ℕ, q.Prime → q∣d → q=p
  · right
    have eq := Nat.eq_prime_pow_of_unique_prime_dvd (show d≠0 by omega) (p:=p) (fun {q} => only q)
    have len : 0<d.primeFactorsList.length := by
      by_contra! bad
      have zero : d.primeFactorsList.length=0 := by omega
      rw [zero,pow_zero] at eq
      omega
    exact (isPrimePow_nat_iff d).mpr ⟨p,_,pp,len,eq.symm⟩
  · left
    push_neg at only
    obtain ⟨q,qp,qd,ne⟩ := only
    have c := (Nat.coprime_primes pp qp).mpr ne.symm
    have both := c.mul_dvd_of_dvd_of_dvd pd qd
    have bound := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0<d)) (Nat.totient_dvd_of_dvd both)
    rw [Nat.totient_mul c,Nat.totient_prime pp,Nat.totient_prime qp] at bound
    have pmin := Nat.minFac_le_of_dvd qp.one_lt qd
    have po := Nat.odd_iff.mp (odd.of_dvd_nat pd)
    have qo := Nat.odd_iff.mp (odd.of_dvd_nat qd)
    have h1 : 2≤p-1 := by have := pp.two_le; omega
    have h2 : 4≤q-1 := by change p≤q at pmin; omega
    exact (Nat.mul_le_mul h1 h2).trans bound

#print axioms totient_large_or_prime_power
end OddFiveSeeds
