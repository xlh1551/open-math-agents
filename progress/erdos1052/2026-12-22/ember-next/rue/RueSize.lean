import RuePeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem rue_size (H : GingerRecord e d j h u g m q k)
    (res : e%6=1) (large : 56≤a) (cp : 1≤c) (small : c≤15)
    (form : e+c=2^a) (range : u=a+r) (lo : 47≤r) (hi : r+3≤a)
    (eq : k+t=2^r) : 6≤c*t ∧ 16384*(c*t)≤2^r := by
  have mid := (hyssop_below (L:=4) H res (by omega) cp small form (by omega)).resolve_left
    (by omega)
  have sc := H.scale
  have gcap := H.cap
  have log := hyssop_log (by omega) cp small form
  have lower := (Nat.pow_le_pow_right (by decide : 0<2)
    (show a+15≤m-2 by omega)).trans_lt H.lower
  rw [pow_add] at lower
  have vl := Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2≤a by omega)
  have kl : k≤2^a := (show k≤2^r by omega).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  have ck := Nat.mul_le_mul small kl
  have main : 2^a*t≤q+2^a ∧ q≤2^a*t+c*k+3+2^a := by
    have aux := hyssop_equation H form range eq
    have ap : 0<2^a := by positivity
    have vp : 0<2^((u+3)/2) := by positivity
    clear * - vl aux ap vp
    rcases aux with ⟨_,z⟩|⟨_,z⟩ <;> constructor <;> omega
  constructor
  · have tp : 6≤t := by
      by_contra! bad
      have := Nat.mul_le_mul_left (2^a) (show t≤5 by omega)
      have ap : 0<2^a := by positivity
      omega
    exact tp.trans (Nat.le_mul_of_pos_left _ cp)
  have cap : t≤2^(m-a) := by
    by_contra! bad
    have cmp := Nat.mul_le_mul_left (2^a) (show 2^(m-a)+1≤t by omega)
    rw [mul_add,←pow_add,show a+(m-a)=m by omega,mul_one] at cmp
    have := H.upper
    omega
  have high := Nat.mul_le_mul (show c≤2^4 by omega) cap
  have fit := Nat.mul_le_mul_left (2^14) high
  rw [←pow_add 2 4,←pow_add] at fit
  exact fit.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

#print axioms rue_size

end FiveSeedForest
