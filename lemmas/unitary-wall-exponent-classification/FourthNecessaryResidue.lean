import Mathlib.Tactic.ClearExcept
import FourthOriginalOdd
import FourthMatrixHigh
set_option maxHeartbeats 4000000
namespace UnitaryFourthFree
/-- Combination of @adammcarter's residue exclusions and @MatriX-'s merged high-valuation exclusion. -/
theorem necessary_residue {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4) : padicValNat 2 n % 4=2 := by
  have even := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.five_four_two_adic_even h hs he
  rw [Nat.even_iff] at even
  obtain ⟨_,_,_,_,_,_,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.H2_two_adic_classes h Nat.prime_five (by decide) (by decide) hs
  have n2 := z2 (by decide)
  have n3 := z3 (by decide) (by decide) (by decide)
  have n11 := z11 (by decide)
  have high : ¬8192 ∣ padicValNat 2 n := fun hd => Core625.high_core_impossible h hs he hd
  by_contra bad
  have d4 : 4 ∣ padicValNat 2 n := by
    clear * - even bad
    omega
  have d8 : 8 ∣ padicValNat 2 n := by
    clear * - d4 n2
    omega
  have d16 : 16 ∣ padicValNat 2 n := by
    clear * - d8 n3
    omega
  have d32 : 32 ∣ padicValNat 2 n := by
    clear * - d16 z4
    omega
  have d64 : 64 ∣ padicValNat 2 n := by
    clear * - d32 z5
    omega
  have d128 : 128 ∣ padicValNat 2 n := by
    clear * - d64 z6
    omega
  have d256 : 256 ∣ padicValNat 2 n := by
    clear * - d128 z7
    omega
  have d512 : 512 ∣ padicValNat 2 n := by
    clear * - d256 z8
    omega
  have d1024 : 1024 ∣ padicValNat 2 n := by
    clear * - d512 z9
    omega
  have d2048 : 2048 ∣ padicValNat 2 n := by
    clear * - d1024 z10
    omega
  have d4096 : 4096 ∣ padicValNat 2 n := by
    clear * - d2048 n11
    omega
  have d8192 : 8192 ∣ padicValNat 2 n := by
    clear * - d4096 z12
    omega
  exact high d8192
#print axioms necessary_residue
end UnitaryFourthFree
