import Mathlib.Tactic.FinCases
import SevenRows18I5J0
import SevenRows18I5J4
import SevenRows18I5J8
import SevenRows18I5J12
import SevenRows18I5J16
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer5 : ∀ j : Fin 18, ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 5 j k = 2^(rowIndex ((5:Fin 7),j,k)) := by
  intro j k
  fin_cases j
  · exact row5_0 k
  · exact row5_1 k
  · exact row5_2 k
  · exact row5_3 k
  · exact row5_4 k
  · exact row5_5 k
  · exact row5_6 k
  · exact row5_7 k
  · exact row5_8 k
  · exact row5_9 k
  · exact row5_10 k
  · exact row5_11 k
  · exact row5_12 k
  · exact row5_13 k
  · exact row5_14 k
  · exact row5_15 k
  · exact row5_16 k
  · exact row5_17 k
end TensorModularMinor.SevenFast18
