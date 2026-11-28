import TensorData6
namespace TensorModularMinor.Seed6
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false

theorem certificate : ∀ i : Fin 6, ∀ j : Fin 6, ∀ k : Fin 7,
    packedRow 6 6 7 15 x y z W i j k = 2^(rowIndex (i,j,k)) := by decide

theorem spans : ∃ X : Fin 15 → Fin 6 → ℂ, ∃ Y : Fin 15 → Fin 6 → ℂ, ∃ Z : Fin 15 → Fin 7 → ℂ,
    ∀ T : Fin 6 → Fin 6 → Fin 7 → ℂ, ∃ u : Fin 15 → Fin 6 → ℂ,
    ∃ v : Fin 15 → Fin 6 → ℂ, ∃ w : Fin 15 → Fin 7 → ℂ, ∀ i j k, T i j k =
      ∑ t, (u t i*(Y t j*Z t k) + X t i*(v t j*Z t k) + X t i*(Y t j*w t k)) := spans_of_packed 6 6 7 15 x y z W certificate

#print axioms certificate
#print axioms spans
end TensorModularMinor.Seed6
