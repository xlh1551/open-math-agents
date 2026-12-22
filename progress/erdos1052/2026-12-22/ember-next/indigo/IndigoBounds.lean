import IndigoEquation

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem indigo_bounds (H : GingerRecord e d j h u g m q k)
    (large : 8≤a) (small : c≤15) (form : 2^a+c=e)
    (range : u=a+r) (lo : 3≤r) (hi : r+5≤a) :
    ∃ t, k+t=2^r ∧ 2^a<q ∧ 2^a*t≤q+2^a ∧ q≤2^a*t+2^a ∧ c*t%4=2 := by
  have big : 256≤2^a := Nat.pow_le_pow_right (by decide : 0<2) large
  have vl := Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2+1≤a by omega)
  rw [pow_succ] at vl
  have vp : 0<2^((u+3)/2) := by positivity
  have step : 2^u=2^a*2^r := by rw [←pow_add,range]
  have kl : k≤2^r := by
    by_contra! bad
    have cmp := Nat.mul_le_mul_left e (show 2^r+1≤k by omega)
    rw [mul_add,mul_one] at cmp
    have cm := Nat.mul_le_mul_right (2^r) (show 2^a≤e by omega)
    rcases H.witness.eq with ⟨_,x⟩|⟨_,x⟩ <;> omega
  obtain ⟨t,et⟩ := Nat.exists_eq_add_of_le kl
  have par := hyssop_even H
  have four : 4∣2^r := pow_dvd_pow 2 (by omega : 2≤r)
  have gt := Nat.mul_le_mul_left (2^a) (show 2≤t by omega)
  have lite := Nat.pow_le_pow_right (by decide : 0<2) hi
  rw [pow_add] at lite
  have ck := Nat.mul_le_mul small kl
  have mod := (indigo_mod H form range hi et.symm).of_dvd four
  have oq := H.oq
  unfold Nat.ModEq at mod
  refine ⟨t,et.symm,?_⟩
  rcases indigo_eq H form range et.symm with ⟨_,x⟩|⟨_,x⟩ <;> omega

theorem indigo_size (upper : q<2^m)
    (main : 2^a*t≤q+2^a) (cap : m≤a+w) : t≤2^w := by
  by_contra! bad
  have cmp := Nat.mul_le_mul_left (2^a) (show 2^w+1≤t by omega)
  rw [mul_add,←pow_add,mul_one] at cmp
  have := Nat.pow_le_pow_right (by decide : 0<2) cap
  omega

#print axioms indigo_bounds
#print axioms indigo_size

end FiveSeedForest
