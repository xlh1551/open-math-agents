import Ternary764Scan0
import Ternary764Scan12
import Ternary764Scan24
import Ternary764Scan36
import Ternary764Scan48
import Ternary764Scan60
import Ternary764Scan72
import Ternary764Scan84
import Ternary764Scan96
import Ternary764Scan108
import Ternary764Scan120
import Ternary764Scan132
import Ternary764Scan144
import Ternary764Scan156
import Ternary764Scan168
import Ternary764Scan180
import Ternary764Scan192
import Ternary764Scan204
import Ternary764Scan216
import Ternary764Scan228
import Ternary764Scan240
import Ternary764Scan252
namespace Ternary764
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
private theorem all_tests : Span 0 256 := (extend 0 132 256 (extend 0 60 132 (extend 0 24 60 (extend 0 12 24 span_0 span_12) (extend 24 36 60 span_24 (extend 36 48 60 span_36 span_48))) (extend 60 96 132 (extend 60 72 96 span_60 (extend 72 84 96 span_72 span_84)) (extend 96 108 132 span_96 (extend 108 120 132 span_108 span_120)))) (extend 132 192 256 (extend 132 156 192 (extend 132 144 156 span_132 span_144) (extend 156 168 192 span_156 (extend 168 180 192 span_168 span_180))) (extend 192 228 256 (extend 192 204 228 span_192 (extend 204 216 228 span_204 span_216)) (extend 228 240 256 span_228 (extend 240 252 256 span_240 span_252)))))
theorem prime_gap {q : ℕ} (qp : q.Prime) (dv : q∣cofactor) : 100000000<q := by
  by_contra! small
  obtain ⟨k,eq⟩ := progression qp dv
  have pos := qp.two_le
  have kp : 0<k := by omega
  have expr : 1528*(256*(k/256)+k%256)+1=q := by omega
  have line := all_tests (k/256) (Nat.zero_le _) (by omega)
  have no := pass line (j:=k%256) (Nat.mod_lt _ (by decide)) (by omega)
  exact no (expr ▸ dv)
end Ternary764
