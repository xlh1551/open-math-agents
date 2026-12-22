import FennelHigh

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fennel_band (band : LantanaBand d j a D k q)
    (size : 16≤a) (deep : 16≤m) (scale : k+2=m)
    (pref : p=D/2^(a-16)) (quot : n=(q-1)/2^(m-16)) :
    p^2<262144*(n+1) ∧ 262144*n<(p+1)^2 := by
  let B := 2^(a-16)
  let Z := 2^(m-16)
  have bp : 0<B := by unfold B;positivity
  have zp : 0<Z := by unfold Z;positivity
  obtain ⟨pl,pu⟩ := nerine_floor D bp
  obtain ⟨nl,nu⟩ := nerine_floor (q-1) zp
  change p=D/B at pref
  change n=(q-1)/Z at quot
  rw [←pref] at pl pu
  rw [←quot] at nl nu
  have ba : 2^a=65536*B := by
    unfold B
    rw [show (65536:ℕ)=2^16 by decide,←pow_add,show 16+(a-16)=a by omega]
  have kz : 2^k=16384*Z := by
    unfold Z
    rw [show (16384:ℕ)=2^14 by decide,←pow_add,show 14+(m-16)=k by omega]
  have lower := band.below
  have upper := band.above
  rw [ba,kz] at lower upper
  have qp := (lantana_bound band).1
  have strict : 0<16384*Z*B^2 := by positivity
  constructor
  · apply lt_of_mul_lt_mul_right _ strict.le
    have s := Nat.mul_le_mul_left (16384*Z) (Nat.pow_le_pow_left pl 2)
    have e := Nat.mul_le_mul_right ((65536*B)^2) (show q≤(n+1)*Z by omega)
    nlinarith only [s,lower,e]
  apply lt_of_mul_lt_mul_right _ strict.le
  have s := Nat.mul_le_mul_left (16384*Z) (Nat.pow_le_pow_left pu.le 2)
  have e := Nat.mul_le_mul_right ((65536*B)^2) (show n*Z+1≤q by omega)
  nlinarith only [s,upper,e]

#print axioms fennel_band

end FiveSeedForest
