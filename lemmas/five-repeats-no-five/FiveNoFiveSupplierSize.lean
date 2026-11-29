import FiveNoFiveSourceResidues

namespace FiveNoFive

private theorem one_mod_three {p : ℕ} (h0 : ¬3 ∣ p) (h2 : p % 3 ≠ 2) : p % 3 = 1 := by omega

/-- The first possible ordinary supplier of 373 is 14173. Below this
point the two prime candidates would supply 5 or a second copy of 13. -/
theorem supplier373_lower {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n) (pm : p ∈ ordinary n S)
    (hit : 373 ∣ p + 1) : 14173 ≤ p := by
  obtain ⟨mem, p2, ns⟩ := Finset.mem_filter.mp pm
  obtain ⟨pp, pn, _⟩ := Nat.mem_primeFactors.mp mem
  have exp := simple D pp p2 pn ns
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have mod := D.simpleResidue p mem p2 exp
  have non3 : ¬3 ∣ p := by
    intro d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
    exact (by decide : ¬373 ∣ 3 + 1) (eq ▸ hit)
  by_contra! h
  obtain ⟨k, hk⟩ := hit
  have small : 373 * k < 373 * 38 := hk ▸ Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (by decide : 14173 < 373 * 38)
  have hk38 : k < 38 := Nat.lt_of_mul_lt_mul_left small
  have evenK := congrArg (fun x : ℕ => x % 2) hk
  change (p + 1) % 2 = (373 * k) % 2 at evenK
  rw [Nat.add_mod, Nat.mul_mod, odd] at evenK
  norm_num at evenK
  have modK := congrArg (fun x : ℕ => x % 3) hk
  change (p + 1) % 3 = (373 * k) % 3 at modK
  rw [Nat.add_mod, Nat.mul_mod, one_mod_three non3 mod] at modK
  norm_num at modK
  have finiteCheck : ∀ i : Fin 38, i.val % 2 = 0 → i.val % 3 = 2 →
      i.val = 2 ∨ i.val = 8 ∨ i.val = 14 ∨ i.val = 20 ∨ i.val = 26 ∨ i.val = 32 := by decide +kernel
  have allowed := finiteCheck ⟨k, hk38⟩ evenK.symm modK.symm
  change k = 2 ∨ k = 8 ∨ k = 14 ∨ k = 20 ∨ k = 26 ∨ k = 32 at allowed
  have expr : p = 373 * k - 1 := by rw [← hk]; simp
  have cases : p = 745 ∨ p = 2983 ∨ p = 5221 ∨ p = 7459 ∨ p = 9697 ∨ p = 11935 := by rw [expr]; rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1 : ¬Nat.Prime 745) pp
  · exact (by norm_num1 : ¬Nat.Prime 2983) pp
  · exact (by norm_num1 : ¬Nat.Prime 5221) pp
  · exact D.noFive (ordinary_successor D pp p2 ns pn (by norm_num1 : Nat.Prime 5) (by decide) (by decide))
  · have d103 := (ten_forced D big h13).2.2.2.2.2.2.1
    have eq := unique_parent_of_13 D d103 mem (show 13 ∣ 1 + 9697 ^ n.factorization 9697 by rw [exp]; decide)
    omega
  · exact (by norm_num1 : ¬Nat.Prime 11935) pp

end FiveNoFive
