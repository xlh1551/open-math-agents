import Mathlib.Tactic.FinCases
import SevenRows8I4J0
import SevenRows8I4J4
namespace TensorModularMinor.SevenFast8
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer4 : ∀ j : Fin 8, ∀ k : Fin 9,
    packedRowFn 7 8 9 23 x y z word 4 j k = 2^(rowIndex ((4:Fin 7),j,k)) := by
  intro j k
  fin_cases j
  · exact row4_0 k
  · exact row4_1 k
  · exact row4_2 k
  · exact row4_3 k
  · exact row4_4 k
  · exact row4_5 k
  · exact row4_6 k
  · exact row4_7 k
end TensorModularMinor.SevenFast8
