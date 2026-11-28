import Mathlib.Tactic.FinCases
import SevenRows8I1J0
import SevenRows8I1J4
namespace TensorModularMinor.SevenFast8
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer1 : ∀ j : Fin 8, ∀ k : Fin 9,
    packedRowFn 7 8 9 23 x y z word 1 j k = 2^(rowIndex ((1:Fin 7),j,k)) := by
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
end TensorModularMinor.SevenFast8
