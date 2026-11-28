import SevenLayer8I0
import SevenLayer8I1
import SevenLayer8I2
import SevenLayer8I3
import SevenLayer8I4
import SevenLayer8I5
import SevenLayer8I6
namespace TensorModularMinor.SevenFast8
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem certificate : ∀ i : Fin 7, ∀ j : Fin 8, ∀ k : Fin 9,
    packedRowFn 7 8 9 23 x y z word i j k = 2^(rowIndex (i,j,k)) := by
  intro i j k
  fin_cases i
  · exact layer0 j k
  · exact layer1 j k
  · exact layer2 j k
  · exact layer3 j k
  · exact layer4 j k
  · exact layer5 j k
  · exact layer6 j k
theorem spans : ∃ X : Fin 23 → Fin 7 → ℂ, ∃ Y : Fin 23 → Fin 8 → ℂ, ∃ Z : Fin 23 → Fin 9 → ℂ,
    ∀ T : Fin 7 → Fin 8 → Fin 9 → ℂ, ∃ u : Fin 23 → Fin 7 → ℂ, ∃ v : Fin 23 → Fin 8 → ℂ,
    ∃ w : Fin 23 → Fin 9 → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(Y t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Y t j*w t k)) :=
  spans_of_lookup 7 8 9 23 x y z word certificate
#print axioms certificate
#print axioms spans
end TensorModularMinor.SevenFast8
