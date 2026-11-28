import TensorSevenGrowth
import SevenTernary39Layer0
import SevenTernary39Layer1
import SevenTernary39Layer2
import SevenTernary39Layer3
import SevenTernary39Layer4
import SevenTernary39Layer5
import SevenTernary39Layer6
namespace TensorTernary.S39
set_option maxRecDepth 22000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 16384
theorem certificate : ∀ i : Fin 7, ∀ j : Fin 39, ∀ k : Fin 40, rowWord 7 39 40 130 x y z word i j k = (2^(TensorModularMinor.rowIndex (i,j,k)),0) := by
  intro i j k
  fin_cases i
  · exact layer0 j k
  · exact layer1 j k
  · exact layer2 j k
  · exact layer3 j k
  · exact layer4 j k
  · exact layer5 j k
  · exact layer6 j k
theorem spans : CriticalTensor.Spans 7 39 40 130 := spans_of_words 7 39 40 130 x y z word certificate
#print axioms spans
end TensorTernary.S39
