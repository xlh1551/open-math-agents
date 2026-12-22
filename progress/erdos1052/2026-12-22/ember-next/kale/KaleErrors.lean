import KaleSecond

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P X T : ℤ} {a b : Bool}

theorem kale_t_error (ha : kaleSign a X=V) (hb : kaleSign b P=N)
    (link : T=P*((q:ℤ)+X)-1) : |T|≤((N*(q+V)+1 : ℕ):ℤ) := by
  rw [link]
  apply (abs_sub _ _).trans
  rw [abs_one,abs_mul,kale_size hb]
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le (q:ℤ) X) (Int.natCast_nonneg N)) _).trans
  rw [kale_size ha,abs_of_nonneg (by positivity : (0:ℤ)≤q)]
  push_cast
  exact le_rfl

theorem kale_third_error (ha : kaleSign a X=V) (hb : kaleSign b P=N)
    (link : T=P*((q:ℤ)+X)-1) (tail : N^2*q+2*N+1≤N^3*B)
    (bound : 10*N^3*B+2*N^2*V*(N*(q+V)+1)≤17*D) :
    |kaleSign a (kaleS3 P X B T-1)-((11*N^4*(B*V) : ℕ):ℤ)|≤((17:ℕ):ℤ)*D := by
  rw [show kaleS3 P X B T-1=(kaleS2 P X B T-1-2*P^2*X*T)+(11*(P^2)^2*B)*X by
        unfold kaleS3;ring,kale_signed_add,kale_signed_mul,ha,kale_signed_square hb]
  push_cast
  rw [show 11*((N:ℤ)^2)^2*B*V=11*(N:ℤ)^4*(B*V) by ring,
    add_sub_cancel_right,kale_absolute,←kale_signed_square hb]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_pow,kale_size hb,kale_size ha,
    abs_of_pos (by decide : (0:ℤ)<2)]
  apply (add_le_add (kale_second_total (B:=B) hb link tail)
    (mul_le_mul_of_nonneg_left (kale_t_error ha hb link) (by positivity : (0:ℤ)≤2*(N:ℤ)^2*V))).trans
  exact_mod_cast bound

#print axioms kale_t_error
#print axioms kale_third_error

end FiveSeedForest
