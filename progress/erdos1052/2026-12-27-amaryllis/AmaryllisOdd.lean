import AlyssumComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

def amyOdds (B : ℕ) : Finset ℕ := (range B).image fun i => 2*i+3

theorem amy_odd_low {B p : ℕ} (hp : p ∈ amyOdds B) : 3 ≤ p := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  omega

theorem amy_odd {B : ℕ} (big : 2 ≤ B) :
    ∃ R : ℕ, B ≤ R ∧ Odd R ∧ (∀ p : ℕ, p.Prime → p ≤ B → p ∣ 16*R) ∧
      R.primeFactors ⊆ amyOdds B := by
  have memOdd (n : ℕ) : n ∈ amyOdds B ↔ 3 ≤ n ∧ Odd n ∧ n ≤ 2*B+1 := by
    constructor
    · intro hn
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      have hi' := mem_range.mp hi
      exact ⟨by omega, ⟨i+1, by omega⟩, by omega⟩
    · rintro ⟨lo, ⟨i, hi⟩, upper⟩
      exact mem_image.mpr ⟨i-1, mem_range.mpr (by omega), by omega⟩
  let R := ∏ n ∈ amyOdds B, n
  have last : 2*(B-1)+3 ∈ amyOdds B := mem_image.mpr ⟨B-1, mem_range.mpr (by omega), rfl⟩
  have lastLe : 2*(B-1)+3 ≤ R := single_le_prod' (f := fun n : ℕ => n)
    (fun _ hn => (by decide : 1 ≤ 3).trans (amy_odd_low hn)) last
  have oddR : Odd R := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.prime_two.prime.not_dvd_finsetProd (S := amyOdds B) (g := fun n => n)
      fun n hn hd => (Nat.not_even_iff_odd.mpr ((memOdd n).mp hn).2.1) (even_iff_two_dvd.mpr hd)
  refine ⟨R, (show B ≤ 2*(B-1)+3 by omega).trans lastLe, oddR, ?_, ?_⟩
  · intro p pp hp
    by_cases eq : p = 2
    · subst p
      exact (by decide : 2 ∣ (16 : ℕ)).trans (dvd_mul_right 16 R)
    have op := pp.odd_of_ne_two eq
    have hmem := (memOdd p).mpr ⟨pp.odd_iff.mp op, op, by omega⟩
    exact (dvd_prod_of_mem (fun n : ℕ => n) hmem).trans (dvd_mul_left R 16)
  · intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr oddR) (even_iff_two_dvd.mpr pd)
    have op := pp.odd_of_ne_two ne
    obtain ⟨n, hn, hd⟩ := (pp.prime.dvd_finsetProd_iff (fun n : ℕ => n)).mp pd
    obtain ⟨lo, _, hi⟩ := (memOdd n).mp hn
    exact (memOdd p).mpr ⟨pp.odd_iff.mp op, op, (Nat.le_of_dvd (by omega) hd).trans hi⟩

#print axioms amy_odd_low
#print axioms amy_odd

end FiveSeedForest
