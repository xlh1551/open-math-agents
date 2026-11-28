import TensorSixAll
/- Exact H3 declaration from @mattdorman’s merged project reduction #14831. -/
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H1_R1_H2_R1
def H3 : Prop :=
  let P (m r : ℕ) :=
    ∃ x : Fin r → Fin 6 → ℂ, ∃ y : Fin r → Fin m → ℂ, ∃ z : Fin r → Fin (m+1) → ℂ,
      ∀ T : Fin 6 → Fin m → Fin (m+1) → ℂ, ∃ u : Fin r → Fin 6 → ℂ,
        ∃ v : Fin r → Fin m → ℂ, ∃ w : Fin r → Fin (m+1) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))
  ∀ m r : ℕ, 6 ≤ m → 3*m-4 ≤ r → P m r → P (m+2) (r+6)

theorem six_step_verified : H3 := by
  intro m r hm _ sp
  exact TensorSixGrowth.six_propagation hm sp
#print axioms six_step_verified
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H1_R1_H2_R1
