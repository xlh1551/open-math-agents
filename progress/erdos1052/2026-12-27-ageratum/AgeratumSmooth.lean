import AgeratumPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

-- The squarefree decomposition follows AniseDecompose.
theorem agr_smooth {D C t x : ℕ} (cp : 0<C) (xx : x=2^(2*t)) :
    ∃ S : Finset ℕ, S.card≤D.factorial*C*2^t ∧
      ∀ n∈Icc 1 (C*x), (∀ p : ℕ, p.Prime → p∣n → p≤D) → n∈S := by
  let pairs : Finset (ℕ × ℕ) := Icc 1 D.factorial ×ˢ Icc 1 (C*2^t)
  let value (pair : ℕ × ℕ) := pair.2^2*pair.1
  refine ⟨pairs.image value, ?_, ?_⟩
  · calc
      (pairs.image value).card ≤ pairs.card := card_image_le
      _ = D.factorial*C*2^t := by
        simp only [pairs, card_product, Nat.card_Icc, Nat.add_sub_cancel_right, Nat.mul_assoc]
  · intro n hn smooth
    obtain ⟨np, nle⟩ := mem_Icc.mp hn
    obtain ⟨b, s, bp, sp, eq, hsq⟩ := Nat.sq_mul_squarefree_of_pos np
    have bd : b∣n := eq ▸ dvd_mul_left _ _
    have bf : b∣D.factorial := calc
      b = ∏ p ∈ b.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
      _ ∣ D.factorial := by
        refine prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
        intro p hp
        have pp := Nat.prime_of_mem_primeFactors hp
        exact Nat.dvd_factorial pp.pos (smooth p pp ((Nat.dvd_of_mem_primeFactors hp).trans bd))
    have sqle : s^2≤(C*2^t)^2 := calc
      s^2 ≤ n := Nat.le_of_dvd np (eq ▸ dvd_mul_right _ _)
      _ ≤ C*x := nle
      _ = C*(2^t)^2 := by rw [xx, Nat.mul_comm 2 t, pow_mul]
      _ ≤ C^2*(2^t)^2 := Nat.mul_le_mul_right _ (by
        simpa only [pow_two, mul_one] using Nat.mul_le_mul_left C (show 1≤C from cp))
      _ = (C*2^t)^2 := (mul_pow _ _ _).symm
    have sle := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp sqle
    exact mem_image.mpr ⟨(b, s), mem_product.mpr
      ⟨mem_Icc.mpr ⟨bp, Nat.le_of_dvd (Nat.factorial_pos _) bf⟩, mem_Icc.mpr ⟨sp, sle⟩⟩, eq⟩

#print axioms agr_smooth

end FiveSeedForest
