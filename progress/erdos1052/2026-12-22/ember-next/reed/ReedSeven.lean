import ReedBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem reed_seven (mp : 0<M) (bp : 0<B) (qp : 0<q) (rp : 0<R) (tp : 0<T)
    (bm : B≤M) (qm : q≤M) (low : 7*M≤R) (room : 64*M^5*R<T)
    (sq : R^2=B*T) (eq : Y^2+B=q*Y+q*(R*T^3)) (dv : T+1∣R*T^3+Y) : False := by
  have width : 64*R<T := by
    have h : 1≤M^5 := by exact Nat.succ_le_of_lt (by positivity)
    have hh := Nat.mul_le_mul_right R (Nat.mul_le_mul_left 64 h)
    rw [mul_one] at hh
    exact hh.trans_lt room
  have large := reed_large qp rp tp sq width eq
  have le := Nat.le_mul_of_pos_right R tp
  rw [mul_assoc] at large
  obtain ⟨a,link⟩ := reed_split dv (by omega)
  rw [←mul_assoc] at large
  have ra := reed_lower tp large link
  have div := reed_divide link sq eq
  have cong := reed_lift sq (reed_reduce tp div)
  have small := reed_small mp bm qm ra.le
  have strict := reed_strict bp (show 7*q≤R by omega) ra
  have bound := reed_limit tp qm (reed_upper (by omega) tp div) room
  exact strict.ne' (cong.eq_of_lt_of_lt (by omega) (by omega))

#print axioms reed_seven

end FiveSeedForest
