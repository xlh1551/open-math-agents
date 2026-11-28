import UnitaryLowValuation
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem lhs_dvd {m e R : ℕ} {P F : Finset ℕ}
    (hR : R ∣ 2 ^ m + 1) (hF : F ⊆ P) :
    R * (1 + 5 ^ e) * ∏ p ∈ F, (p + 1) ∣ (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) :=
  mul_dvd_mul (mul_dvd_mul hR dvd_rfl) (Finset.prod_dvd_prod_of_subset _ _ _ hF)

theorem kill_v5 {m e R : ℕ} {P F : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hR : R ∣ 2 ^ m + 1) (hF : F ⊆ P)
    (h : 5 ^ (e + 1) ∣ R * (1 + 5 ^ e) * ∏ p ∈ F, (p + 1)) : False := by
  have h1 := h.trans (lhs_dvd hR hF)
  rw [E] at h1
  have e1 : 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p = 5 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [e1, pow_succ] at h1
  have h2 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
  rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h2 with h3 | h3
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
      (Nat.prime_five.dvd_of_dvd_pow h3)
    norm_num at this
  · obtain ⟨p, hp, h4⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp h4
    exact h5 (this ▸ hp)

theorem mod_of_dvd_two_mod_four {d m : ℕ} (hd : d ∣ m) (hd2 : d % 2 = 1) (hm : m % 4 = 2) :
    m % (2 * (2 * d)) = 2 * d := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k % 4 = 2 := by
    have h1 := Nat.mul_mod d k 4
    have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    have hk4 : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases hd4 with h | h <;> interval_cases hkk : k % 4 <;> simp_all
  have hd0 : 0 < d := by omega
  have hk' : k = 4 * (k / 4) + 2 := by omega
  rw [hk', show d * (4 * (k / 4) + 2) = 2 * d + 2 * (2 * d) * (k / 4) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
