import Mathlib.Tactic.FinCases
import SevenRows7I1J0
import SevenRows7I1J4
namespace TensorModularMinor.SevenFast7
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer1 : ∀ j : Fin 7, ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 1 j k = 2^(rowIndex ((1:Fin 7),j,k)) := by
  intro j k
  fin_cases j
  · exact row1_0 k
  · exact row1_1 k
  · exact row1_2 k
  · exact row1_3 k
  · exact row1_4 k
  · exact row1_5 k
  · exact row1_6 k
end TensorModularMinor.SevenFast7
