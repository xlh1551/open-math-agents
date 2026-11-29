import FiveLeafWeights

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private def testBound (a b q : ℕ) (mode : Bool) : ℚ :=
  (1+1/(2:ℚ)^a)*(1+1/(5:ℚ)^b)*(∏s∈smallLeaves.erase q,weight mode s)*tailFactor

set_option maxRecDepth 8192 in
private theorem numerical :
    testBound 12 2 7 false<2 ∧ testBound 12 2 19 false<2 ∧
    testBound 12 4 13 true<2 ∧ testBound 12 4 31 false<2 := by decide +kernel

private theorem excluded {n k q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (low : k≤n.factorization 5) (mode : Bool) (abs : mode=true → q=13)
    (num : testBound 12 k q mode<2) : q∈simple n := by
  by_contra missing
  have room := leaf_mass h hs four mode (fun b => (abs b) ▸ missing) q missing
  have bin : (1:ℚ)+1/2^(padicValNat 2 n) ≤ 1+1/2^12 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (large_parent_of_three h hs four).1)
  have five : (1:ℚ)+1/5^n.factorization 5 ≤ 1+1/5^k := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) low)
  have pos : 0≤∏s∈smallLeaves.erase q,weight mode s := by
    apply Finset.prod_nonneg
    intro s mem
    have sm := Finset.mem_of_mem_erase mem
    have lb : 2≤s := by
      by_contra! z
      have alt : s=0 ∨ s=1 := by omega
      rcases alt with rfl|rfl <;> norm_num [smallLeaves] at sm
    have sl : (2:ℚ)≤s := by exact_mod_cast lb
    unfold weight
    split_ifs <;> first | positivity | exact B_nonneg (by omega)
  have tail : 0≤tailFactor := by decide +kernel
  exact (not_le_of_gt num) (room.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul bin five (by positivity) (by positivity)) pos) tail))

/-- Fixed small prime divisors on the four-divisible binary branch, even
when the five-exponent is too large to factor the two initial values. -/
theorem seven_thirteen_nineteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    7∈simple n ∧ 13∈simple n ∧ 19∈simple n ∧ (4≤n.factorization 5 → 31∈simple n) := by
  have ep := (Nat.prime_five.pow_dvd_iff_le_factorization h.2.ne').mp (((hs 5).mpr rfl).2.2)
  have q7 := excluded h hs four ep false (by decide) numerical.1
  have q19 := excluded h hs four ep false (by decide) numerical.2.1
  refine ⟨q7,?_,q19,fun lo => excluded h hs four lo false (by decide) numerical.2.2.2⟩
  by_cases lo : 4≤n.factorization 5
  · exact excluded h hs four lo true (by decide) numerical.2.2.1
  · obtain ⟨hP,_,E⟩ := setup h hs
    obtain ⟨_,s2,_,_,_,_,s7,s8⟩ := facts hP (hK5 _) E
    have alt : n.factorization 5=2 ∨ n.factorization 5=3 := by omega
    rcases alt with eq|eq
    · exact s7 13 (by decide) (by decide) (by decide) (by rw [eq];decide)
    · obtain ⟨p,t,pp,pr,_,pd,_,_,_,_,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
      have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton];omega) pd
      exact (s8 3 Nat.prime_three (by decide) (by decide) (by rw [eq];decide) p pm (by omega)).elim

end FiveLeafProduct
