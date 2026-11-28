import FourthPrimeIntervalTable
import FourthSeedSieve
import FourthOriginalExtended
namespace UnitaryFourthFree.Interval
theorem through_1013 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (hm : 128 ≤ padicValNat 2 n) (h4 : padicValNat 2 n % 4=2) :
    ∀ q : ℕ, q.Prime → 7 ≤ q → q ≤ 1013 → ¬q ∣ padicValNat 2 n := by
  obtain ⟨hp,h5,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hs
  rw [he] at E
  intro q hq hl hu
  by_cases small : q ≤ 420
  · exact (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.sieve hp h5 E h4).1 q hq hl small
  rcases classification hq (by omega) hu with prior|fresh
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.nsieve hp h5 E h4 q prior
  · exact UnitaryFourthFree.Seed.eleven_sieve_exceptions h hs he hm h4 q fresh

theorem lower_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (hm : 128 ≤ padicValNat 2 n) (h4 : padicValNat 2 n % 4=2)
    (h3 : ¬3 ∣ padicValNat 2 n) (h5 : ¬5 ∣ padicValNat 2 n) : 2038 ≤ padicValNat 2 n := by
  let m := padicValNat 2 n
  have hd : m/2 ∣ m := ⟨2,by dsimp [m]; omega⟩
  let q := (m/2).minFac
  have qp : q.Prime := Nat.minFac_prime (by dsimp [m]; omega)
  have qd := Nat.minFac_dvd (m/2)
  change q ∣ m/2 at qd
  have qm := qd.trans hd
  have hq2 : q ≠ 2 := by intro hh; rw [hh] at qd; dsimp [m] at qd; omega
  have hq3 : q ≠ 3 := fun hh => h3 (hh ▸ qm)
  have hq5 : q ≠ 5 := fun hh => h5 (hh ▸ qm)
  have hq7 := smallPrime qp hq2 hq3 hq5
  have hbig : 1013 < q := by
    by_contra hl
    exact through_1013 h hs he hm h4 q qp hq7 (by omega) qm
  have hnext := nextPrime qp hbig
  have hl := Nat.le_of_dvd (by dsimp [m]; omega : 0 < m/2) qd
  dsimp [m] at hl
  omega
#print axioms through_1013
#print axioms lower_bound
end UnitaryFourthFree.Interval
