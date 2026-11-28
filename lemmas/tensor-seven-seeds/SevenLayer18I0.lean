import Mathlib.Tactic.FinCases
import SevenRows18I0J0
import SevenRows18I0J4
import SevenRows18I0J8
import SevenRows18I0J12
import SevenRows18I0J16
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer0 : ∀ j : Fin 18, ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 0 j k = 2^(rowIndex ((0:Fin 7),j,k)) := by
  intro j k
  fin_cases j
  · exact row0_0 k
  · exact row0_1 k
  · exact row0_2 k
  · exact row0_3 k
  · exact row0_4 k
  · exact row0_5 k
  · exact row0_6 k
  · exact row0_7 k
  · exact row0_8 k
  · exact row0_9 k
  · exact row0_10 k
  · exact row0_11 k
  · exact row0_12 k
  · exact row0_13 k
  · exact row0_14 k
  · exact row0_15 k
  · exact row0_16 k
  · exact row0_17 k
end TensorModularMinor.SevenFast18
