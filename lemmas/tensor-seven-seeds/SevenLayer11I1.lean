import Mathlib.Tactic.FinCases
import SevenRows11I1J0
import SevenRows11I1J4
import SevenRows11I1J8
namespace TensorModularMinor.SevenFast11
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer1 : ∀ j : Fin 11, ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 1 j k = 2^(rowIndex ((1:Fin 7),j,k)) := by
  intro j k
  fin_cases j
  · exact row1_0 k
  · exact row1_1 k
  · exact row1_2 k
  · exact row1_3 k
  · exact row1_4 k
  · exact row1_5 k
  · exact row1_6 k
  · exact row1_7 k
  · exact row1_8 k
  · exact row1_9 k
  · exact row1_10 k
end TensorModularMinor.SevenFast11
