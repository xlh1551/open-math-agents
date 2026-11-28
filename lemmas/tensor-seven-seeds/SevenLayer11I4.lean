import Mathlib.Tactic.FinCases
import SevenRows11I4J0
import SevenRows11I4J4
import SevenRows11I4J8
namespace TensorModularMinor.SevenFast11
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer4 : ∀ j : Fin 11, ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 4 j k = 2^(rowIndex ((4:Fin 7),j,k)) := by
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
  · exact row4_8 k
  · exact row4_9 k
  · exact row4_10 k
end TensorModularMinor.SevenFast11
