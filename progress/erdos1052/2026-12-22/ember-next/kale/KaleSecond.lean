import KalePolynomial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P X T : ℤ} {a b : Bool}

theorem kale_second_error (hb : kaleSign b P=N) (link : T=P*((q:ℤ)+X)-1)
    (bound : N^2*q+2*N+1≤5*D) :
    |kaleSign b (kaleS2 P X B T-1)-((9*N^3*B : ℕ):ℤ)|≤((5:ℕ):ℤ)*D := by
  rw [kale_s2 link,show 9*P^3*B-P^2*q+2*P-1=
      (-(P^2*q)+2*P-1)+(9*P^2*B)*P by ring,kale_signed_add,kale_signed_mul,
      hb,kale_signed_square hb]
  push_cast
  rw [show 9*(N:ℤ)^2*B*N=9*(N:ℤ)^3*B by ring,add_sub_cancel_right,kale_absolute,←kale_signed_square hb]
  apply (kale_tail_error (q:=q) hb).trans
  exact_mod_cast bound

theorem kale_second_total (hb : kaleSign b P=N) (link : T=P*((q:ℤ)+X)-1)
    (bound : N^2*q+2*N+1≤N^3*B) :
    |kaleS2 P X B T-1|≤((10*N^3*B : ℕ):ℤ) := by
  rw [kale_s2 link,show 9*P^3*B-P^2*q+2*P-1=
      (-(P^2*q)+2*P-1)+9*P^3*B by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (kale_tail_error (q:=q) hb) _).trans
  rw [abs_mul,abs_mul,abs_pow,kale_size hb,abs_of_pos (by decide : (0:ℤ)<9),
    abs_of_nonneg (by positivity : (0:ℤ)≤B)]
  exact_mod_cast (by nlinarith only [bound] :
    N^2*q+2*N+1+9*N^3*B≤10*N^3*B)

#print axioms kale_second_error
#print axioms kale_second_total

end FiveSeedForest
