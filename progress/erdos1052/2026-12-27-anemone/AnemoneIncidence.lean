import AnemoneHits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

noncomputable def anmZ (M j p i : ℕ) : ℚ :=
  ∑ t ∈ angRoots p, if M*i ≡ t*(M*j+1) [MOD p] then (1 : ℚ) else 0

theorem anm_first (M j p J : ℕ) :
    (∑ i ∈ Icc 1 J, anmZ M j p i) = ∑ t ∈ angRoots p, ((anmHits M j p t J).card : ℚ) := by
  unfold anmZ
  rw [Finset.sum_comm]
  simp only [Finset.sum_boole, anmHits]

theorem anm_second (M j p q J : ℕ) :
    (∑ i ∈ Icc 1 J, anmZ M j p i * anmZ M j q i) =
      ∑ t ∈ angRoots p, ∑ u ∈ angRoots q, ((anmHits M j p t J ∩ anmHits M j q u J).card : ℚ) := by
  let f (t i : ℕ) : ℚ := if M*i ≡ t*(M*j+1) [MOD p] then 1 else 0
  let g (u i : ℕ) : ℚ := if M*i ≡ u*(M*j+1) [MOD q] then 1 else 0
  change (∑ i ∈ Icc 1 J, (∑ t ∈ angRoots p, f t i) * (∑ u ∈ angRoots q, g u i)) = _
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have both : anmHits M j p t J ∩ anmHits M j q u J = (Icc 1 J).filter
      (fun i => M*i ≡ t*(M*j+1) [MOD p] ∧ M*i ≡ u*(M*j+1) [MOD q]) := by
    ext i
    simp only [anmHits, Finset.mem_inter, Finset.mem_filter]
    tauto
  have term (i : ℕ) : f t i * g u i =
      if M*i ≡ t*(M*j+1) [MOD p] ∧ M*i ≡ u*(M*j+1) [MOD q] then (1 : ℚ) else 0 := by
    by_cases hp : M*i ≡ t*(M*j+1) [MOD p]
    · by_cases hq : M*i ≡ u*(M*j+1) [MOD q] <;> simp [f, g, hp, hq]
    · simp [f, g, hp]
  rw [both]
  simp only [term, Finset.sum_boole]

theorem anm_range {M j p i : ℕ} (pp : Nat.Prime p) : 0 ≤ anmZ M j p i ∧ anmZ M j p i ≤ 2 := by
  unfold anmZ
  refine ⟨Finset.sum_nonneg (fun _ _ => by split <;> norm_num), ?_⟩
  calc
    _ ≤ ∑ _t ∈ angRoots p, (1 : ℚ) := Finset.sum_le_sum (fun _ _ => by split <;> norm_num)
    _ = ((angRoots p).card : ℚ) := by simp [nsmul_eq_mul]
    _ ≤ 2 := by exact_mod_cast ang_two pp

theorem anm_success {M j p i t : ℕ} (ht : t ∈ angRoots p) (mod : M*i ≡ t*(M*j+1) [MOD p]) :
    1 ≤ anmZ M j p i := by
  let f (u : ℕ) : ℚ := if M*i ≡ u*(M*j+1) [MOD p] then 1 else 0
  have hf : f t = 1 := if_pos mod
  change 1 ≤ ∑ u ∈ angRoots p, f u
  rw [← hf]
  exact Finset.single_le_sum (f := f) (fun _ _ => by unfold f; split <;> norm_num) ht

#print axioms anm_first
#print axioms anm_second
#print axioms anm_range
#print axioms anm_success

end FiveSeedForest
