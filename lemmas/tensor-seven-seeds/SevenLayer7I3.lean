import Mathlib.Tactic.FinCases
import SevenRows7I3J0
import SevenRows7I3J4
namespace TensorModularMinor.SevenFast7
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer3 : ∀ j : Fin 7, ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 3 j k = 2^(rowIndex ((3:Fin 7),j,k)) := by
  intro j k
  fin_cases j
  · exact row3_0 k
  · exact row3_1 k
  · exact row3_2 k
  · exact row3_3 k
  · exact row3_4 k
  · exact row3_5 k
  · exact row3_6 k
end TensorModularMinor.SevenFast7
