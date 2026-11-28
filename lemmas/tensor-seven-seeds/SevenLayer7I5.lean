import Mathlib.Tactic.FinCases
import SevenRows7I5J0
import SevenRows7I5J4
namespace TensorModularMinor.SevenFast7
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer5 : ∀ j : Fin 7, ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 5 j k = 2^(rowIndex ((5:Fin 7),j,k)) := by
  intro j k
  fin_cases j
  · exact row5_0 k
  · exact row5_1 k
  · exact row5_2 k
  · exact row5_3 k
  · exact row5_4 k
  · exact row5_5 k
  · exact row5_6 k
end TensorModularMinor.SevenFast7
