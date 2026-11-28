import SevenLayer11I0
import SevenLayer11I1
import SevenLayer11I2
import SevenLayer11I3
import SevenLayer11I4
import SevenLayer11I5
import SevenLayer11I6
namespace TensorModularMinor.SevenFast11
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem certificate : ∀ i : Fin 7, ∀ j : Fin 11, ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word i j k = 2^(rowIndex (i,j,k)) := by
  intro i j k
  fin_cases i
  · exact layer0 j k
  · exact layer1 j k
  · exact layer2 j k
  · exact layer3 j k
  · exact layer4 j k
  · exact layer5 j k
  · exact layer6 j k
theorem spans : ∃ X : Fin 33 → Fin 7 → ℂ, ∃ Y : Fin 33 → Fin 11 → ℂ, ∃ Z : Fin 33 → Fin 12 → ℂ,
    ∀ T : Fin 7 → Fin 11 → Fin 12 → ℂ, ∃ u : Fin 33 → Fin 7 → ℂ, ∃ v : Fin 33 → Fin 11 → ℂ,
    ∃ w : Fin 33 → Fin 12 → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(Y t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Y t j*w t k)) :=
  spans_of_lookup 7 11 12 33 x y z word certificate
#print axioms certificate
#print axioms spans
end TensorModularMinor.SevenFast11
