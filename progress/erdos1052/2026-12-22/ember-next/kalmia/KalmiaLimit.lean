import KalmiaSide

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kalmia_limit (H : KalmiaSide e d j h u q C) :
    0<d ∧ C≤2^u ∧ q^2*2^(4*h)<2^(e+u+12) := by
  have step (k : ℕ) (limit : q*2^(2*h)<2^k) (eq : k*2=e+u+12) :
      q^2*2^(4*h)<2^(e+u+12) := by
    have b := Nat.pow_lt_pow_left limit (by decide : (2:ℕ)≠0)
    rwa [mul_pow,←pow_mul,←pow_mul,eq,show 2*h*2=4*h by omega] at b
  rcases H with ⟨rfl,H⟩|⟨rfl,f,a,rfl,H⟩
  · have := H.split
    exact ⟨lt_trans (by decide) H.big,show 0<2^u by positivity,step _ H.limit (by omega)⟩
  have := H.split
  have := H.lt
  exact ⟨lt_trans (by decide) H.big,le_rfl,step _ H.limit (by omega)⟩

theorem kalmia_small (H : KalmiaSide e d j h u q C)
    (bad : e+15<4*h+Nat.log 2 e) (pos : 0<e) :
    16*q^2<2^u*e := by
  have lim := (kalmia_limit H).2.2
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^(4*h)))
  calc
    16*q^2*2^(4*h) < 16*2^(e+u+12) := by
      rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left lim (by decide)
    _ ≤ 2^u*2^(Nat.log 2 e)*2^(4*h) := by
      rw [show (16:ℕ)=2^4 by decide,←pow_add,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^u*e*2^(4*h) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 pos.ne'))

theorem kalmia_q (small : 16*q^2<2^u*e) (fac : e=p*r)
    (window : 2^(u+r)≤4*p) : q<p := by
  have step : 2^u*r≤4*p := by
    rw [pow_add] at window
    exact (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=r)).le).trans window
  rw [fac,mul_left_comm] at small
  have := Nat.mul_le_mul_left p step
  by_contra! le
  nlinarith only [small,this,Nat.pow_le_pow_left le 2,Nat.zero_le (p^2)]

#print axioms kalmia_limit
#print axioms kalmia_small
#print axioms kalmia_q

end FiveSeedForest
