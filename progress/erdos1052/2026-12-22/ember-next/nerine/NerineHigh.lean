import NerineQuotient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_high (H : LantanaBand d j a D k q) (shape : j=a+h)
    (oh : h%2=1) (lo : 5*2^k+2≤2*q) (hi : q≤3*2^k) : False := by
  have lower : 25*2^a<16*D := by
    by_contra! bad
    have p : 0<2^k*(2^a)^2 := by positivity
    nlinarith only [H.above,Nat.mul_le_mul_right ((2^a)^2) lo,
      Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left bad 2),p]
  have upper : 16*D<28*2^a := by
    by_contra! bad
    nlinarith only [H.below,Nat.mul_le_mul_right ((2^a)^2) hi,
      Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left bad 2),Nat.zero_le (2^k*(2^a)^2)]
  let Z := 2^(a-4)
  have la := H.large
  have eq : 2^a=Z*16 := by
    unfold Z
    rw [show (16:ℕ)=2^4 by decide,←pow_add,Nat.sub_add_cancel la]
  have sum := H.sum
  rw [show j=h+4+(a-4) by omega,pow_add 2 (h+4)] at sum
  rw [eq] at lower upper
  change d+D=2^(h+4)*Z at sum
  have zp : 0<Z := by unfold Z;positivity
  obtain ⟨l,r⟩ := nerine_floor (d-1) zp
  rw [add_mul,one_mul] at r
  have dp := H.pos
  have lt : (d-1)/Z+25<2^(h+4) := by
    apply lt_of_mul_lt_mul_right _ zp.le
    rw [add_mul];omega
  have gt : 2^(h+4)<(d-1)/Z+29 := by
    apply lt_of_mul_lt_mul_right _ zp.le
    rw [add_mul];omega
  have pref := nerine_prefix H.legal (a-4)
  have rem := nerine_cycle (h+4)
  unfold Z at lt gt
  rcases (show (h+4)%4=1 ∨ (h+4)%4=3 by omega) with u|u <;> rw [u] at rem <;> omega

#print axioms nerine_high

end FiveSeedForest
