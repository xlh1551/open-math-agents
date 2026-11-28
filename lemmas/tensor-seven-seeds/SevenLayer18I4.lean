import Mathlib.Tactic.FinCases
import SevenRows18I4J0
import SevenRows18I4J4
import SevenRows18I4J8
import SevenRows18I4J12
import SevenRows18I4J16
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer4 : ∀ j : Fin 18, ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 4 j k = 2^(rowIndex ((4:Fin 7),j,k)) := by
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
  · exact row4_11 k
  · exact row4_12 k
  · exact row4_13 k
  · exact row4_14 k
  · exact row4_15 k
  · exact row4_16 k
  · exact row4_17 k
end TensorModularMinor.SevenFast18
