import FiveRootThirteenWeights
import FiveSparseRows37

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def seedTest (rows : List WeightRow) (T : ℚ) (a K q : ℕ) : ℚ :=
    (1+1/(2:ℚ)^16)*(1+1/(5:ℚ)^16)*(∏ p∈smallLeaves.erase q,seedWeight rows T a K p)*tailFactor

theorem force_seed {n q a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5)
    (rows : List WeightRow) (valid : validRows rows q=true)
    (T : ℚ) (tl : 1≤T) (tu : T≤3/2) (kl : 2≤K)
    (source : ∀ p∈simple n, 3∣p+1 → seedWeight rows T a K p≤T)
    (extra : ∀ p∈simple n, a∣p+1 → K≤p) (cert : seedTest rows T a K q<2) : q∈simple n := by
  by_contra missing
  have room := mass_for_weight h hs missing (seedWeight rows T a K) (fun _ => seed_bounds tl tu kl)
    (seed_steps h hs res rows missing valid T tl tu kl source extra)
  have bin : (1:ℚ)+1/2^(padicValNat 2 n) ≤ 1+1/2^16 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have five : (1:ℚ)+1/5^n.factorization 5 ≤ 1+1/5^16 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) large)
  have posW : 0≤∏s∈smallLeaves.erase q,seedWeight rows T a K s := by
    apply Finset.prod_nonneg
    intro s mem
    have sm := Finset.mem_of_mem_erase mem
    have lb : 2≤s := by
      by_contra! z
      have alt : s=0 ∨ s=1 := by omega
      rcases alt with rfl|rfl <;> norm_num [smallLeaves] at sm
    exact (by dsimp [component];positivity : 0≤component s).trans (seed_bounds tl tu kl lb).1
  have tail : 0≤tailFactor := by decide +kernel
  exact (not_le_of_gt cert) (room.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul bin five (by positivity) (by positivity)) posW) tail))

set_option maxRecDepth 8192 in
private theorem first_test : seedTest certificate103 (envelope 283) 0 2 103<2 := by decide +kernel

theorem exists_small_supplier {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    ∃ p∈simple n, 3∣p+1 ∧ p<283 := by
  by_contra! allLarge
  obtain ⟨hP,_,_⟩ := setup h hs
  apply no_103_when_five_two_mod_four h hs res
  apply force_seed h hs res big large certificate103 valid103 (envelope 283) (by decide +kernel) (by decide +kernel) (by decide : 2≤2) _ _ first_test
  · intro p pm edge
    exact (seed_bounds (by decide +kernel : 1≤envelope 283) (by decide +kernel : envelope 283≤3/2) (by decide : 2≤2) (hP p pm).1.two_le).2.trans
      (B_anti (by decide : 2≤283) (allLarge p pm edge))
  · intro p pm _;exact (hP p pm).1.two_le

end FiveLeafProduct
