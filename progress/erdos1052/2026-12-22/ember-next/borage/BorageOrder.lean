import BoragePhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem borage_order (H : Aconite D Y p w u v t n z) : v<u := by
  have vr := H.vr
  have ou := H.odd
  have ot := H.tail
  have size := H.size
  have room := H.room
  by_contra! small
  have uv : u<v := by omega
  let m := min (2*u) v
  have mv : m≤v := min_le_right _ _
  have mu : m≤2*u := min_le_left _ _
  have expand := borage_expand H (r:=m+1) (by omega) (by omega)
  have drop : 2^(m+1)∣2^u*2^v*t := by
    rw [←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have md : D+2^u+2^(2*u) ≡ 2^v*t [MOD 2^(m+1)] := by
    rw [mul_comm 2 u,pow_mul]
    exact expand.trans (by simpa using drop.modEq_zero_nat.add_left (2^v*t))
  have r := borage_difference (by omega : 2*u≠v) (by omega : t%2=1) m rfl md
  have dv := borage_divisor H
  rw [min_eq_left small] at dv
  obtain ⟨X,eq⟩ := dv
  have := borage_phase H.legal (by omega : 1≤u) eq (show u≤m by unfold m;omega) r
  unfold m at *
  omega

#print axioms borage_order

end FiveSeedForest
