import MyrtleCombine

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem myrtle_distance (fac : e=p*r) (res : e%6=1) (gap : r=p+g) (sep : 0<g) :
    6∣g ∧ 6≤g := by
  have h : (p%6)*(r%6)%6=1 := by rwa [fac,Nat.mul_mod] at res
  have tab : ∀ a<6,∀ b<6,a*b%6=1 → a=b := by decide +kernel
  have := tab _ (Nat.mod_lt p (by decide : 0<6)) _ (Nat.mod_lt r (by decide : 0<6)) h
  omega

theorem myrtle_g (even : g%2=0) : g^2≤2^g := by
  have aux (k : ℕ) : 2*k≤2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      by_cases z : k=0
      · subst k;decide
      rw [pow_succ];omega
  have h := Nat.pow_le_pow_left (aux (g/2)) 2
  rwa [←pow_mul,show g/2*2=g by omega,show 2*(g/2)=g by omega] at h

theorem myrtle_product (near : p≤r)
    (sq : X^2=8*B*T) (gs : g^2≤T) (small : 16*q^2<B*(p*r))
    (window : B*T^3≤2*p^2) :
    4*g*q≤X*r ∧ X*T≤4*p := by
  have cap : p*r≤r^2 := by nlinarith only [Nat.mul_le_mul_right r near]
  constructor
  · have cmp := Nat.mul_le_mul gs small.le
    have second := Nat.mul_le_mul_left (T*B) cap
    have ref := congrArg (· * r^2) sq
    by_contra! no
    nlinarith only [cmp,second,ref,Nat.pow_lt_pow_left no (by decide : (2:ℕ)≠0),
      Nat.zero_le (T*B*r^2)]
  by_contra! no
  nlinarith only [window,congrArg (· * T^2) sq,
    Nat.pow_lt_pow_left no (by decide : (2:ℕ)≠0),Nat.zero_le (p^2)]

#print axioms myrtle_distance
#print axioms myrtle_g
#print axioms myrtle_product

end FiveSeedForest
