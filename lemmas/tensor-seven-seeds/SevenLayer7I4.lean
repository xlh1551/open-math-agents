import Mathlib.Tactic.FinCases
import SevenRows7I4J0
import SevenRows7I4J4
namespace TensorModularMinor.SevenFast7
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer4 : ∀ j : Fin 7, ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 4 j k = 2^(rowIndex ((4:Fin 7),j,k)) := by
  intro j k
  fin_cases j
  · exact row4_0 k
  · exact row4_1 k
  · exact row4_2 k
  · exact row4_3 k
  · exact row4_4 k
  · exact row4_5 k
  · exact row4_6 k
end TensorModularMinor.SevenFast7
