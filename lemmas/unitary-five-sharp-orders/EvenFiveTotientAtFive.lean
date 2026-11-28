import EvenFiveFullOrders
namespace EvenFiveOrders

private theorem odd_phi_four {s : ℕ} (odd : Odd s) (hs : 5≤s) : 4≤s.totient := by
  rcases OddFiveSeeds.totient_large_or_prime_power hs odd with large|power
  · omega
  obtain ⟨p,k,hp,rfl⟩ := (isPrimePow_iff_pow_succ s).mp power
  have pp := Nat.prime_iff.mpr hp
  have pd := dvd_pow_self p (Nat.succ_ne_zero k)
  have po := Nat.odd_iff.mp (odd.of_dvd_nat pd)
  have nz : 0<p^(k+1) := pow_pos pp.pos _
  by_cases three : p=3
  · subst p
    have steps : 2≤k+1 := by
      by_contra! bad
      have zero : k=0 := by omega
      simp [zero] at hs
    have dv := Nat.totient_dvd_of_dvd (pow_dvd_pow 3 steps)
    have z := Nat.le_of_dvd (Nat.totient_pos.mpr nz) dv
    change 6≤_ at z
    omega
  · have v := Nat.le_of_dvd (Nat.totient_pos.mpr nz) (Nat.totient_dvd_of_dvd pd)
    rw [Nat.totient_prime pp] at v
    have := pp.two_le
    omega

theorem five_totient_cutoff {d : ℕ} (odd : Odd d) (five : 5∣d) (d5 : d≠5) (d15 : d≠15) :
    16≤d.totient := by
  obtain ⟨s,rfl⟩ := five
  have os := odd.of_dvd_nat (dvd_mul_left s 5)
  have bs : 5≤s := by have := Nat.odd_iff.mp os; omega
  by_cases again : 5∣s
  · have dv := Nat.totient_dvd_of_dvd (Nat.mul_dvd_mul (dvd_refl 5) again)
    have pp : 0<5*s := by omega
    have z := Nat.le_of_dvd (Nat.totient_pos.mpr pp) dv
    change 20≤_ at z
    omega
  · rw [Nat.totient_mul (Nat.prime_five.coprime_iff_not_dvd.mpr again),Nat.totient_prime Nat.prime_five]
    have := odd_phi_four os bs
    omega

#print axioms five_totient_cutoff
end EvenFiveOrders
