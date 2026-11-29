import FiveNoFiveObstruction

namespace FiveNoFive

/-- An odd divisor congruent to 2 modulo 3 must contain one of the
four possible repeated primes in that residue class. -/
theorem odd_divisor_ne_two_mod_three {n u : ℕ} {S : Finset ℕ} (D : Data n S)
    (un : u ∣ n) (odd : ¬2 ∣ u) (avoid : ∀ b ∈ ([11,17,41,53] : List ℕ), ¬b ∣ u) :
    u % 3 ≠ 2 := by
  intro r
  obtain ⟨p, pp, pu, pr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 u r
  have p2 : p ≠ 2 := fun eq => odd (eq ▸ pu)
  have ps : p ∉ S := by
    intro pm
    have cases : p = 11 ∨ p = 17 ∨ p = 41 ∨ p = 53 ∨ p = 19 ∨ p = 79 := by
      rcases D.shape with h|h <;> rw [h] at pm <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at pm <;> tauto
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact avoid 11 (by decide) pu
    · exact avoid 17 (by decide) pu
    · exact avoid 41 (by decide) pu
    · exact avoid 53 (by decide) pu
    · contradiction
    · contradiction
  exact bad_residue D pp p2 pr ps (pu.trans un)

/-- A composite divisor of an ordinary shift can disqualify its parent
without factoring that divisor. -/
theorem block_complement {p u : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (out : outside p)
    (hit : u ∣ p + 1) (odd : ¬2 ∣ u) (bad : u % 3 = 2)
    (avoid : ∀ b ∈ ([11,17,41,53] : List ℕ), ¬b ∣ u) : Forbidden p := by
  intro n S D pn
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pn,D.perfect.2.ne'⟩
  have sh := shift D pm
  rw [simple D pp p2 pn (outside_actual D out), pow_one, Nat.add_comm 1] at sh
  have cop := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (fun he => odd (even_iff_two_dvd.mp he)))
  exact odd_divisor_ne_two_mod_three D (cop.dvd_of_dvd_mul_left (hit.trans sh)) odd avoid bad

end FiveNoFive
