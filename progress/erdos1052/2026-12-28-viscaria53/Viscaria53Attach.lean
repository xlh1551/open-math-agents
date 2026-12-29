import Viscaria53Table

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S K L X Z : Finset ℕ} {r : VsaRow} {t : ℚ}

/-- The residual product must lie in one common interval after
scaling by the tabulated numerator and denominator. -/
def vsaLive (n : ℕ) (S : Finset ℕ) (r : VsaRow) : Prop :=
  ∃ W : Finset ℕ, vltReady n S W r.1.toFinset ∧
    1/vsaDelta ≤ vsaP r * arnRatio W ∧ vsaP r * arnRatio W ≤ vsaDelta

theorem vsa_attach (ready : vltReady n S (K \ L) (X ∪ Z))
    (mask : K ∩ L = X) (matchrow : vsaMatch r X Z t) (tp : 0 < t)
    (low : t/vsaDelta ≤ arnRatio K) (high : arnRatio K ≤ t * vsaDelta) :
    vsaLive n S r := by
  obtain ⟨pool, coeff⟩ := matchrow
  have inner : K \ (K ∩ L) = K \ L := by
    ext q
    simp only [mem_sdiff, mem_inter]
    tauto
  have price := tus_ratio (show K ∩ L ⊆ K from inter_subset_left)
  rw [inner, mask] at price
  have eq : t * (vsaP r * arnRatio (K \ L)) = arnRatio K := by
    rw [←mul_assoc, mul_comm t, coeff, mul_comm]
    exact price
  refine ⟨K \ L, ?_, le_of_mul_le_mul_left ?_ tp, le_of_mul_le_mul_left ?_ tp⟩
  · rw [pool]
    exact ready
  · rw [eq, ←mul_div_assoc, mul_one]
    exact low
  rw [eq]
  exact high

#print axioms vsa_attach

end FiveSeedForest
