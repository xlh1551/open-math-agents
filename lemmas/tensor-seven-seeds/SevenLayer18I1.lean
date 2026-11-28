import Mathlib.Tactic.FinCases
import SevenRows18I1J0
import SevenRows18I1J4
import SevenRows18I1J8
import SevenRows18I1J12
import SevenRows18I1J16
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer1 : ∀ j : Fin 18, ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 1 j k = 2^(rowIndex ((1:Fin 7),j,k)) := by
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
  · exact row1_11 k
  · exact row1_12 k
  · exact row1_13 k
  · exact row1_14 k
  · exact row1_15 k
  · exact row1_16 k
  · exact row1_17 k
end TensorModularMinor.SevenFast18
