import OrlayaPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem or_divisor (tp : 0<t) (high : t+2≤h) (eq : h-1=t*n) (odd : Odd n) :
    2^t+1∣2^(2*t-2)*(2^h-2)+1 := by
  have pos : 1≤2^t := Nat.one_le_pow _ _ (by decide)
  have dv : 2^t+1∣2^(h-1)+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^t) 1
  have sub : 2^t+1∣2^(2*t)-1 := by
    refine ⟨2^t-1,?_⟩
    rw [mul_comm 2 t,pow_mul,pow_two,Nat.mul_sub,mul_one,add_mul,one_mul]
    omega
  have base : 2^h=2^(h-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤h)]
  have shift : 2^(2*t)=2^(2*t-2)*4 := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.sub_add_cancel (by omega : 2≤2*t)]
  have combo : 2^(2*t-2)*(2^h-2)+1+(2^(2*t)-1)=
      (2^(2*t-2)*2)*(2^(h-1)+1) := by
    have high₂ : 2≤2^h := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤h by omega)
    have pos₂ : 1≤2^(2*t) := Nat.one_le_pow _ _ (by decide)
    have h1 : 2^(2*t-2)*(2^h-2)+2^(2*t-2)*2=2^(2*t-2)*2^h := by
      rw [←mul_add,Nat.sub_add_cancel high₂]
    nlinarith only [h1,congrArg (2^(2*t-2)*·) base,shift,Nat.sub_add_cancel pos₂]
  apply (Nat.dvd_add_iff_left sub).mpr
  rw [combo]
  exact dvd_mul_of_dvd_right dv _

theorem or_double (path : OrPath d j h a) (tp : 0<t) (high : t+2≤h)
    (fit : 2*t≤a+2) (dv : t∣h-1) : t*2∣h-1 := by
  obtain ⟨n,eq⟩ := dv
  rcases Nat.even_or_odd n with even|odd
  · rw [eq]
    exact mul_dvd_mul_left _ (even_iff_two_dvd.mp even)
  have prime := (path (2*t-2) (by omega)).2
  have hit := (Nat.dvd_prime prime).mp (or_divisor tp high eq odd)
  have pos : 1≤2^t := Nat.one_le_pow _ _ (by decide)
  have bound : 2^t*4≤2^h := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) high
  have low := Nat.le_mul_of_pos_left (2^h-2) (by positivity : 0<2^(2*t-2))
  omega

theorem or_growing (path : OrPath d j h a) (high : 3≤h) (length : a+2≤h)
    (fit : 2^b≤a+2) : 2^b∣h-1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ] at fit ⊢
    have tp : 0<2^b := by positivity
    exact or_double path tp (by omega) (by omega) (ih (by omega))

#print axioms or_divisor
#print axioms or_double
#print axioms or_growing

end FiveSeedForest
