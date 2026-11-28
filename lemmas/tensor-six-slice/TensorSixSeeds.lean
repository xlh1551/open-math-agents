import TensorSeed6
import TensorSeed7
import TensorVerified20
import TensorVerified21
import Mathlib.Algebra.Order.Floor.Div

/-! Exact finite seed statements proposed by @mattdorman, project PR #14831. -/
namespace TensorModularMinor
/-- The two smallest parity seeds and the perfect six-by-twenty-by-twenty-one seed. -/
theorem first_three :
  ∀ m : ℕ, (m=6 ∨ m=7 ∨ m=20) →
    let r := 6*m*(m+1) ⌈/⌉ (2*m+5)
    ∃ x : Fin r → Fin 6 → ℂ, ∃ y : Fin r → Fin m → ℂ, ∃ z : Fin r → Fin (m+1) → ℂ,
      ∀ T : Fin 6 → Fin m → Fin (m+1) → ℂ, ∃ u : Fin r → Fin 6 → ℂ,
        ∃ v : Fin r → Fin m → ℂ, ∃ w : Fin r → Fin (m+1) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))

:= by
  intro m hm
  rcases hm with rfl | rfl | rfl
  · exact Seed6.spans
  · exact Seed7.spans
  · exact Fast20.spans

/-- The first odd seed after the predicted six-slice count drops by one. -/
theorem fourth :
  ∃ x : Fin 59 → Fin 6 → ℂ, ∃ y : Fin 59 → Fin 21 → ℂ, ∃ z : Fin 59 → Fin 22 → ℂ,
    ∀ T : Fin 6 → Fin 21 → Fin 22 → ℂ, ∃ u : Fin 59 → Fin 6 → ℂ,
      ∃ v : Fin 59 → Fin 21 → ℂ, ∃ w : Fin 59 → Fin 22 → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := Fast21.spans

#print axioms first_three
#print axioms fourth
end TensorModularMinor
