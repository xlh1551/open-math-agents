import FiveNoFiveSmallBinary
import FiveNoFiveSupplierComplete

namespace FiveNoFive

theorem large_prime_index {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25 ≤ padicValNat 2 n) : ∃ p, p.Prime ∧ p ∣ padicValNat 2 n ∧ 1543 ≤ p := by
  let a := padicValNat 2 n
  change 25 ≤ a at big
  have prime := Nat.minFac_prime (show a ≠ 1 by omega)
  have root := Nat.minFac_dvd a
  by_cases lo : a.minFac < 1543
  · have eq := small_prime_index D prime root lo
    obtain ⟨k, hk⟩ := (show 7 ∣ a from eq ▸ root)
    have kd : k ∣ a := hk ▸ dvd_mul_left _ _
    have one : k ≠ 1 := by rintro rfl; omega
    have kp := Nat.minFac_prime one
    have div := Nat.minFac_dvd k
    refine ⟨k.minFac,kp,div.trans kd,?_⟩
    by_contra! small
    have seven := small_prime_index D kp (div.trans kd) small
    have k7 : 7 ∣ k := seven ▸ div
    exact additionalIndex49 D (show 49 ∣ a from hk ▸ Nat.mul_dvd_mul_left 7 k7)
  · exact ⟨a.minFac,prime,root,by omega⟩

/-- For small ordinary primes only 3, 43, and the possible 11-square
factor 61 can bypass an ordinary supplier in these branches. -/
theorem small_unique_ordinary_source {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n)
    (mode : S = {11,17,19,41,79} ∨ n.factorization 11 = 2)
    (qm : q ∈ ordinary n S) (small : q < 3087) (ne3 : q ≠ 3) (ne43 : q ≠ 43) (ne61 : q ≠ 61) :
    ∃! p, p ∈ ordinary n S ∧ q ∣ p + 1 := by
  obtain ⟨mem, q2, ns⟩ := Finset.mem_filter.mp qm
  obtain ⟨qp, qn, _⟩ := Nat.mem_primeFactors.mp mem
  have notDiv : ¬1024 ∣ q - 1 := by
    intro hit
    obtain ⟨k,hk⟩ := hit
    have pos := qp.two_le
    have lim : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases lim with rfl|rfl|rfl
    · exact (by norm_num1 : ¬Nat.Prime 1025) ((show q = 1025 by omega) ▸ qp)
    · exact (by norm_num1 : ¬Nat.Prime 2049) ((show q = 2049 by omega) ▸ qp)
    · exact (by norm_num1 : ¬Nat.Prime 3073) ((show q = 3073 by omega) ▸ qp)
  have no2 : ¬q ∣ 1 + 2 ^ (padicValNat 2 n) := by
    intro hit
    exact (small_binary_source D qp q2 small (by rwa [Nat.add_comm 1] at hit)).elim ne3 ne43
  have no11 : ¬q ∣ 1 + 11 ^ n.factorization 11 := by
    intro d
    rcases mode with h|e
    · exact notDiv (shift_order (j := 9) qp q2
        (dvd_trans (by decide : 512 ∣ 2048) (exp11_2048_of_41 D h big h13)) d)
    · rw [e] at d
      change q ∣ 2 * 61 at d
      rcases qp.dvd_mul.mp d with d|d
      · exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
      · exact ne61 ((Nat.prime_dvd_prime_iff_eq qp (by norm_num1)).mp d)
  obtain ⟨p, pm, hit⟩ := ordinary_source_of_misses D h13 qp q2 qn notDiv no2 no11
  obtain ⟨pin,p2,ps⟩ := Finset.mem_filter.mp pm
  exact ⟨p, ⟨pm,hit⟩, fun t ht => ordinary_owner D qp q2 ns (Nat.prime_of_mem_primeFactors pin)
    p2 ps (Nat.dvd_of_mem_primeFactors pin) hit t ht.1 ht.2⟩

end FiveNoFive
#print axioms FiveNoFive.large_prime_index
#print axioms FiveNoFive.small_unique_ordinary_source
