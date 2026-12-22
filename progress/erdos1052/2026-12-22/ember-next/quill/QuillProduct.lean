import QuillGlobal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- Two small relative deficits give a small relative deficit for the product. -/
theorem quill_product {P : ℕ} (da : d≤A) (fb : f≤B)
    (left : 8*P*(A-d)≤A) (right : 8*P*(B-f)≤B) :
    4*P*(A*B-d*f)≤A*B := by
  have diff : A*B-d*f=(A-d)*B+d*(B-f) := by
    have le := Nat.mul_le_mul da fb
    have sum : (A-d)*B+d*(B-f)+d*f=A*B := by
      rw [add_assoc,←mul_add,Nat.sub_add_cancel fb,←add_mul,Nat.sub_add_cancel da]
    omega
  have first := Nat.mul_le_mul_right B left
  have second := (Nat.mul_le_mul_left d right).trans (Nat.mul_le_mul_right B da)
  rw [diff,mul_add]
  rw [show 8*P*(A-d)*B=2*(4*P*((A-d)*B)) by ring] at first
  rw [show d*(8*P*(B-f))=2*(4*P*(d*(B-f))) by ring] at second
  omega

theorem quill_deficit (near : (A-d)*2^h≤2*A) (room : t+4≤h) :
    8*2^t*(A-d)≤A := by
  have le := (Nat.mul_le_mul_left (A-d)
    (Nat.pow_le_pow_right (by decide : 0<2) room)).trans near
  rw [pow_add,show (A-d)*(2^t*2^4)=2*(8*2^t*(A-d)) by ring] at le
  omega

#print axioms quill_product
#print axioms quill_deficit

end FiveSeedForest
