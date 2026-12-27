import AnemoneVariance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {M r J : ℕ} {z : ℕ×ℕ}

noncomputable def anmHeavy (M r J : ℕ) : Finset (ℕ×ℕ) :=
  (Icc 1 J).biUnion fun j =>
    anmUpper (anmScore (andmSet M r) M j) J (Nat.log 2 r) ×ˢ ({j} : Finset ℕ)

theorem anm_heavy (M : ℕ) (large : 2^21≤Nat.log 2 r) (size : 2^(64*r)≤J) :
    40*(anmHeavy M r J).card ≤ J^2 := by
  let S := andmSet M r
  have pr : ∀ p∈S,Nat.Prime p ∧ 8192≤p ∧ p≤2^(2*r) := fun _ h => (andm_mem.mp h).1
  have pm : ∀ p∈S,¬p∣M := fun _ h => (andm_mem.mp h).2
  let F (j : ℕ) := anmUpper (anmScore S M j) J (Nat.log 2 r) ×ˢ ({j} : Finset ℕ)
  have bound : (anmHeavy M r J).card ≤ ∑ j∈Icc 1 J,(F j).card := card_biUnion_le
  calc
    _ ≤ 40*(∑ j∈Icc 1 J,(F j).card) := Nat.mul_le_mul_left 40 bound
    _ = ∑ j∈Icc 1 J,40*(F j).card := mul_sum _ _ _
    _ ≤ ∑ _j∈Icc 1 J,J := by
      apply sum_le_sum
      intro j _
      simpa only [F,card_product,card_singleton,mul_one] using anm_exception S pr pm large size j
    _ = J^2 := by simp [Nat.card_Icc,pow_two]

theorem anm_light (hz : z∈(Icc 1 J) ×ˢ (Icc 1 J)) (light : z∉anmHeavy M r J) :
    anmScore (andmSet M r) M z.2 z.1 ≤ 95*(Nat.log 2 r:ℚ)/128 := by
  by_contra! bad
  obtain ⟨i,j⟩ := mem_product.mp hz
  exact light (mem_biUnion.mpr ⟨z.2,j,mem_product.mpr
    ⟨mem_filter.mpr ⟨i,bad⟩,mem_singleton_self z.2⟩⟩)

#print axioms anm_heavy
#print axioms anm_light

end FiveSeedForest
