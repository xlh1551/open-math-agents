import EustomaBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Z : ℕ}

theorem eust_edges (pb : P*B=2*U) (pp : 4≤P) (lo : U≤2*T) (hi : T<U) :
    (P*T+1)^2+1 ≤ (P*T)^2+P^2*B ∧ (P*T)^2+P^2*B < (P*T+2)^2 := by
  have val : P^2*B=2*(P*U) := by rw [sq,mul_assoc,pb];ring
  rw [val]
  constructor
  · nlinarith only [Nat.mul_le_mul_left P (show T+1≤U from hi),pp]
  · nlinarith only [Nat.mul_le_mul_left P lo]

theorem eust_between (zp : 0<Z) (pb : P*B=2*U) (pp : 4≤P)
    (lo : U≤2*T) (hi : T<U) (tiny : R<Z^2)
    (eq : D^2+R=Z^2*((P*T)^2+P^2*B)) :
    P*T*Z+Z<D ∧ D<P*T*Z+2*Z := by
  obtain ⟨left,right⟩ := eust_edges pb pp lo hi
  have low := Nat.mul_le_mul_left (Z^2) left
  have high := Nat.mul_lt_mul_of_pos_left right (show 0<Z^2 by positivity)
  rw [←eq,mul_add,mul_one] at low
  rw [←eq] at high
  constructor
  · by_contra! no
    have cmp := Nat.pow_le_pow_left no 2
    rw [show (P*T*Z+Z)^2=Z^2*(P*T+1)^2 by ring] at cmp
    omega
  · by_contra! no
    have cmp := Nat.pow_le_pow_left no 2
    rw [show (P*T*Z+2*Z)^2=Z^2*(P*T+2)^2 by ring] at cmp
    omega

theorem eust_prefix (H : EustData e d f x j h u t (2*k) q)
    (sq : q=2^u+T^2) (high : u<k) :
    (d-1)/2^(h-2+u)+2+2^(k+1-u)*T=2^(j-(h-2+u)) := by
  have pb : 2^(k+1-u)*2^u=2*2^k := by
    rw [←pow_add,Nat.sub_add_cancel (by omega),pow_succ,mul_comm]
  have pp : 4≤2^(k+1-u) := by
    exact (show 4≤2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨lo,hi⟩ := eust_roots H sq high
  have ⟨left,right⟩ := eust_between (by positivity : 0<2^(h-2+u)) pb pp lo hi
    (eust_error H) (eust_balance H sq high)
  have sc := H.scale
  have hh := H.high.high
  exact bell_prefix H.high.big H.high.below (by omega) left right

#print axioms eust_edges
#print axioms eust_between
#print axioms eust_prefix

end FiveSeedForest
