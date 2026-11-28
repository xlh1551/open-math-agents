import Mathlib.Tactic.FinCases
import SevenRows11I2J0
import SevenRows11I2J4
import SevenRows11I2J8
namespace TensorModularMinor.SevenFast11
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer2 : ∀ j : Fin 11, ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 2 j k = 2^(rowIndex ((2:Fin 7),j,k)) := by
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
end TensorModularMinor.SevenFast11
