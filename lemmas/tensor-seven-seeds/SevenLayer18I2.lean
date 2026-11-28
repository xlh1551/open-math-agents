import Mathlib.Tactic.FinCases
import SevenRows18I2J0
import SevenRows18I2J4
import SevenRows18I2J8
import SevenRows18I2J12
import SevenRows18I2J16
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer2 : ∀ j : Fin 18, ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 2 j k = 2^(rowIndex ((2:Fin 7),j,k)) := by
  intro j k
  fin_cases j
  · exact row2_0 k
  · exact row2_1 k
  · exact row2_2 k
  · exact row2_3 k
  · exact row2_4 k
  · exact row2_5 k
  · exact row2_6 k
  · exact row2_7 k
  · exact row2_8 k
  · exact row2_9 k
  · exact row2_10 k
  · exact row2_11 k
  · exact row2_12 k
  · exact row2_13 k
  · exact row2_14 k
  · exact row2_15 k
  · exact row2_16 k
  · exact row2_17 k
end TensorModularMinor.SevenFast18
