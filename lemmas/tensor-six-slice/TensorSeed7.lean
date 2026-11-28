import TensorData7
namespace TensorModularMinor.Seed7
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false

theorem certificate : ∀ i : Fin 6, ∀ j : Fin 7, ∀ k : Fin 8,
    packedRow 6 7 8 18 x y z W i j k = 2^(rowIndex (i,j,k)) := by decide

theorem spans : ∃ X : Fin 18 → Fin 6 → ℂ, ∃ Y : Fin 18 → Fin 7 → ℂ, ∃ Z : Fin 18 → Fin 8 → ℂ,
    ∀ T : Fin 6 → Fin 7 → Fin 8 → ℂ, ∃ u : Fin 18 → Fin 6 → ℂ,
    ∃ v : Fin 18 → Fin 7 → ℂ, ∃ w : Fin 18 → Fin 8 → ℂ, ∀ i j k, T i j k =
      ∑ t, (u t i*(Y t j*Z t k) + X t i*(v t j*Z t k) + X t i*(Y t j*w t k)) := spans_of_packed 6 7 8 18 x y z W certificate

#print axioms certificate
#print axioms spans
end TensorModularMinor.Seed7
