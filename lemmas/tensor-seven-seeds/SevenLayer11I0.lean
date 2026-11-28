import Mathlib.Tactic.FinCases
import SevenRows11I0J0
import SevenRows11I0J4
import SevenRows11I0J8
namespace TensorModularMinor.SevenFast11
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem layer0 : ∀ j : Fin 11, ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 0 j k = 2^(rowIndex ((0:Fin 7),j,k)) := by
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
end TensorModularMinor.SevenFast11
