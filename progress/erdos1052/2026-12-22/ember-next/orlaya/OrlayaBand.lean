import NigellaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem or_round (cap : q<2^k) (bound : 2^a* q + 2^k < 2^a*2^k + 2^a) :
    2^k≤2^a*(2^k-q) := by
  have pos : 0<2^k-q := by omega
  rcases le_total k a with le|le
  · exact (Nat.pow_le_pow_right (by decide : 0<2) le).trans (Nat.le_mul_of_pos_right _ pos)
  have h : 2^k=2^a*2^(k-a) := by rw [←pow_add,Nat.add_sub_of_le le]
  rw [h] at bound ⊢
  have aux : q+2^(k-a)<2^a*2^(k-a)+1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^a))
    rw [mul_add,mul_add (2^a) _ 1,mul_one]
    exact bound
  apply Nat.mul_le_mul_left
  omega

theorem or_band (band : LantanaBand d j L D (k-2) q) (cap : q<2^k)
    (big : 2≤k) (short : 2^L≤2^a*(2*2^L-D)) :
    2^k≤2^(a+1)*(2^k-q) := by
  have high := band.high
  have eq : 2^k=4*2^(k-2) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.add_sub_of_le big]
  have bound : 2^a*D+2^L≤2^a*(2*2^L) := by
    rw [Nat.mul_sub] at short
    have : 0<2^L := by positivity
    omega
  have sq : 2^a*D^2+2*(2^L)^2≤4*2^a*(2^L)^2 := by
    nlinarith only [Nat.mul_le_mul_right (2*2^L) bound,
      Nat.mul_le_mul_left (2^a*D) high.le]
  apply or_round cap
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((2^L)^2))
  rw [eq,pow_succ]
  nlinarith only [Nat.mul_le_mul_left (2^(k-2)) sq,
    Nat.mul_lt_mul_of_pos_left band.above (by positivity : 0<2^a)]

theorem or_near (band : LantanaBand d j L D (k-2) q) (cap : q<2^k)
    (big : 2≤k) (lower : 5*e*(2^k-q)<2^k*E) (thin : 2^(a+1)*E≤5*e) :
    2^a*(2*2^L-D)<2^L := by
  by_contra! short
  have bd := or_band band cap big short
  nlinarith only [lower,Nat.mul_le_mul_right E bd,Nat.mul_le_mul_right (2^k-q) thin]

#print axioms or_round
#print axioms or_band
#print axioms or_near

end FiveSeedForest
