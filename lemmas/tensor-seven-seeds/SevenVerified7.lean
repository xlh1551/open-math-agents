import SevenLayer7I0
import SevenLayer7I1
import SevenLayer7I2
import SevenLayer7I3
import SevenLayer7I4
import SevenLayer7I5
import SevenLayer7I6
namespace TensorModularMinor.SevenFast7
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem certificate : ∀ i : Fin 7, ∀ j : Fin 7, ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word i j k = 2^(rowIndex (i,j,k)) := by
  intro i j k
  fin_cases i
  · exact layer0 j k
  · exact layer1 j k
  · exact layer2 j k
  · exact layer3 j k
  · exact layer4 j k
  · exact layer5 j k
  · exact layer6 j k
theorem spans : ∃ X : Fin 20 → Fin 7 → ℂ, ∃ Y : Fin 20 → Fin 7 → ℂ, ∃ Z : Fin 20 → Fin 8 → ℂ,
    ∀ T : Fin 7 → Fin 7 → Fin 8 → ℂ, ∃ u : Fin 20 → Fin 7 → ℂ, ∃ v : Fin 20 → Fin 7 → ℂ,
    ∃ w : Fin 20 → Fin 8 → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(Y t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Y t j*w t k)) :=
  spans_of_lookup 7 7 8 20 x y z word certificate
#print axioms certificate
#print axioms spans
end TensorModularMinor.SevenFast7
