import UnitaryCore25Nonexistence
import Mathlib.Data.Nat.Squarefree
namespace UnitaryGeneral
/-- The odd component outside 25 can be any squarefree number coprime to five. -/
theorem no_squarefree_extension (a s : ℕ) (hs : Squarefree s) (h5 : ¬ 5 ∣ s) :
    ¬ Erdos1052.IsUnitaryPerfect (2^a * 5^2 * s) := by
  have hn : 2^a * 5^2 * s ≠ 0 := mul_ne_zero (by positivity) hs.ne_zero
  have fact (p : ℕ) : (2^a * 5^2 * s).factorization p =
      (2^a).factorization p + (5^2).factorization p + s.factorization p := by
    rw [Nat.factorization_mul (by positivity) hs.ne_zero,
        Nat.factorization_mul (by positivity) (by decide : (5:ℕ)^2≠0)]
    rfl
  intro hu
  apply core25_impossible _ hu
  · intro p
    constructor
    · rintro ⟨hp,hp2,hd⟩
      by_contra hp5
      have htwo : ¬ p ∣ 2^a := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      have hf : ¬ p ∣ 5^2 := fun h => hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h))
      have hle := (hp.pow_dvd_iff_le_factorization hn).1 hd
      rw [fact,Nat.factorization_eq_zero_of_not_dvd htwo,Nat.factorization_eq_zero_of_not_dvd hf] at hle
      have := hs.natFactorization_le_one p
      omega
    · rintro rfl
      exact ⟨Nat.prime_five,by decide,((dvd_mul_left (5^2) (2^a)).mul_right s)⟩
  · rw [fact,Nat.factorization_eq_zero_of_not_dvd h5]
    have h2 : ¬5 ∣ 2^a := fun h => (by decide : ¬5∣2) (Nat.prime_five.dvd_of_dvd_pow h)
    rw [Nat.factorization_eq_zero_of_not_dvd h2]
    simpa only [zero_add, add_zero] using (Nat.factorization_pow_self (n:=2) Nat.prime_five)
#print axioms no_squarefree_extension
end UnitaryGeneral
