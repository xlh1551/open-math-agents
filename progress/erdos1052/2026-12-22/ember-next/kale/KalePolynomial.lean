import KaleEstimates

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def kaleS1 (P X : ℤ) := P+P^2*X
def kaleS2 (P X B T : ℤ) := kaleS1 P X+P*(9*P^2*B-T)
def kaleS3 (P X B T : ℤ) := kaleS2 P X B T+P^2*X*(11*P^2*B-2*T)

variable {P X T : ℤ}

theorem kale_s2 (link : T=P*((q:ℤ)+X)-1) :
    kaleS2 P X B T=9*P^3*B-P^2*q+2*P := by
  rw [link]
  unfold kaleS2 kaleS1
  ring

theorem kale_absolute (a : Bool) (Z : ℤ) : |kaleSign a Z|=|Z| := by
  cases a <;> simp [kaleSign]

theorem kale_size {a : Bool} (ha : kaleSign a P=N) : |P|=(N:ℤ) := by
  rw [←kale_absolute a P,ha,abs_of_nonneg (by positivity : (0:ℤ)≤N)]

theorem kale_signed_square {a : Bool} (ha : kaleSign a P=N) : P^2=(N:ℤ)^2 := by
  rw [←kale_size ha,sq_abs]

theorem kale_signed_mul (a : Bool) (Y Z : ℤ) :
    kaleSign a (Y*Z) = Y*kaleSign a Z := by
  cases a <;> simp [kaleSign]

theorem kale_signed_add (a : Bool) (Y Z : ℤ) :
    kaleSign a (Y+Z) = kaleSign a Y+kaleSign a Z := by
  cases a <;> simp [kaleSign,add_comm]

theorem kale_first_error {a b : Bool} (ha : kaleSign a X=V) (hb : kaleSign b P=N)
    (bound : N+1≤D) :
    |kaleSign a (kaleS1 P X-1)-((1*N^2*V : ℕ):ℤ)|≤((1:ℕ):ℤ)*D := by
  rw [show kaleS1 P X-1=(P-1)+P^2*X by unfold kaleS1;ring,
    kale_signed_add,kale_signed_mul,ha,kale_signed_square hb]
  push_cast
  rw [one_mul,one_mul,add_sub_cancel_right,kale_absolute]
  have := abs_sub P 1
  rw [kale_size hb,abs_one] at this
  omega

theorem kale_tail_error {b : Bool} (hb : kaleSign b P=N) :
    |-(P^2*(q:ℤ))+2*P-1|≤((N^2*q+2*N+1 : ℕ):ℤ) := by
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_neg,abs_mul,abs_pow,abs_mul,kale_size hb,
    abs_of_nonneg (by positivity : (0:ℤ)≤q),abs_one,abs_of_pos (by decide : (0:ℤ)<2)]
  push_cast
  exact le_rfl

#print axioms kale_s2
#print axioms kale_absolute
#print axioms kale_size
#print axioms kale_signed_square
#print axioms kale_signed_mul
#print axioms kale_signed_add
#print axioms kale_first_error
#print axioms kale_tail_error

end FiveSeedForest
