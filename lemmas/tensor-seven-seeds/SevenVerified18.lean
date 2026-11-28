import SevenLayer18I0
import SevenLayer18I1
import SevenLayer18I2
import SevenLayer18I3
import SevenLayer18I4
import SevenLayer18I5
import SevenLayer18I6
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem certificate : ∀ i : Fin 7, ∀ j : Fin 18, ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word i j k = 2^(rowIndex (i,j,k)) := by
  intro i j k
  fin_cases i
  · exact layer0 j k
  · exact layer1 j k
  · exact layer2 j k
  · exact layer3 j k
  · exact layer4 j k
  · exact layer5 j k
  · exact layer6 j k
theorem spans : ∃ X : Fin 57 → Fin 7 → ℂ, ∃ Y : Fin 57 → Fin 18 → ℂ, ∃ Z : Fin 57 → Fin 19 → ℂ,
    ∀ T : Fin 7 → Fin 18 → Fin 19 → ℂ, ∃ u : Fin 57 → Fin 7 → ℂ, ∃ v : Fin 57 → Fin 18 → ℂ,
    ∃ w : Fin 57 → Fin 19 → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(Y t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Y t j*w t k)) :=
  spans_of_lookup 7 18 19 57 x y z word certificate
#print axioms certificate
#print axioms spans
end TensorModularMinor.SevenFast18
