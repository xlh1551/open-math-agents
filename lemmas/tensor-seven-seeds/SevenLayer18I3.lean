import Mathlib.Tactic.FinCases
import SevenRows18I3J0
import SevenRows18I3J4
import SevenRows18I3J8
import SevenRows18I3J12
import SevenRows18I3J16
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer3 : ∀ j : Fin 18, ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 3 j k = 2^(rowIndex ((3:Fin 7),j,k)) := by
  intro j k
  fin_cases j
  · exact row3_0 k
  · exact row3_1 k
  · exact row3_2 k
  · exact row3_3 k
  · exact row3_4 k
  · exact row3_5 k
  · exact row3_6 k
  · exact row3_7 k
  · exact row3_8 k
  · exact row3_9 k
  · exact row3_10 k
  · exact row3_11 k
  · exact row3_12 k
  · exact row3_13 k
  · exact row3_14 k
  · exact row3_15 k
  · exact row3_16 k
  · exact row3_17 k
end TensorModularMinor.SevenFast18
