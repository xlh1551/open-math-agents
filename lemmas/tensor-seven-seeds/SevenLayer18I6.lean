import Mathlib.Tactic.FinCases
import SevenRows18I6J0
import SevenRows18I6J4
import SevenRows18I6J8
import SevenRows18I6J12
import SevenRows18I6J16
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer6 : ∀ j : Fin 18, ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 6 j k = 2^(rowIndex ((6:Fin 7),j,k)) := by
  intro j k
  fin_cases j
  · exact row6_0 k
  · exact row6_1 k
  · exact row6_2 k
  · exact row6_3 k
  · exact row6_4 k
  · exact row6_5 k
  · exact row6_6 k
  · exact row6_7 k
  · exact row6_8 k
  · exact row6_9 k
  · exact row6_10 k
  · exact row6_11 k
  · exact row6_12 k
  · exact row6_13 k
  · exact row6_14 k
  · exact row6_15 k
  · exact row6_16 k
  · exact row6_17 k
end TensorModularMinor.SevenFast18
