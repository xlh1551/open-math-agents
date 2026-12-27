import AnthyllisEuler

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {s Z p : ℕ}

theorem aty_subset (s : ℕ) (cover : AlyCover Z) :
    alyFamily (2^(31*s)) Z ⊆ (andmSet 1 (31*s)).powerset := by
  intro A ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  have free := (mem_filter.mp hb).1
  obtain ⟨bp,limit,_⟩ := aly_free_mem free
  apply mem_powerset.mpr
  intro p hp
  obtain ⟨pp,no⟩ := aly_coprime free hp
  have lower : 2^64<p := lt_of_not_ge fun h => no (cover p pp h)
  have high := (Nat.le_of_dvd bp (Nat.dvd_of_mem_primeFactors hp)).trans limit
  exact andm_mem.mpr ⟨⟨pp,by omega,high.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩,
    pp.not_dvd_one⟩

theorem aty_density (big : 8192≤p) : 0≤alnDensity p ∧ alnDensity p≤(1:ℚ)/p := by
  have pq : 0<(p:ℚ) := by exact_mod_cast (show 0<p by omega)
  refine ⟨(aln_density (by omega : 3<p)).1.le,?_⟩
  unfold alnDensity
  exact (div_le_div_iff₀ (sq_pos_of_pos pq) pq).mpr (by nlinarith only [pq])

theorem aty_lower (s : ℕ) (zp : 0<Z) (cover : AlyCover Z) :
    20*(s:ℚ)*alyEuler Z ≤ ∏ p∈andmSet 1 (31*s),(1+(1:ℚ)/p) := by
  have sub := aty_subset s cover
  rw [prod_one_add]
  refine le_trans (aly_lower s zp cover) ?_
  calc
    _ ≤ ∑ A∈alyFamily (2^(31*s)) Z,∏ p∈A,(1:ℚ)/p := by
      apply sum_le_sum
      intro A hA
      have small (p : ℕ) (hp : p∈A) : 8192≤p :=
        (andm_mem.mp (mem_powerset.mp (sub hA) hp)).1.2.1
      exact prod_le_prod (fun p hp => (aty_density (small p hp)).1)
        (fun p hp => (aty_density (small p hp)).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => prod_nonneg fun _ _ => by positivity)

#print axioms aty_subset
#print axioms aty_density
#print axioms aty_lower

end FiveSeedForest
