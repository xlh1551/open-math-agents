import HyssopTrial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hyssop_size (upper : q<2^m) (high : 2^a<q)
    (main : 2^a*t≤q+2^a) (small : c≤2^L) (mid : m+L≤a+w)
    (res : c*t%4=2) (wide : 2≤w) : c*t<2^w := by
  have ma : a<m := by
    by_contra! h
    exact (not_lt.mpr (Nat.pow_le_pow_right (by decide : 0<2) h)) (high.trans upper)
  have cap : t≤2^(m-a) := by
    by_contra! bad
    have cmp := Nat.mul_le_mul_left (2^a) (show 2^(m-a)+1≤t by omega)
    rw [mul_add,←pow_add,show a+(m-a)=m by omega,mul_one] at cmp
    omega
  have le := Nat.mul_le_mul small cap
  rw [←pow_add] at le
  have bound := le.trans (Nat.pow_le_pow_right (by decide : 0<2) (show L+(m-a)≤w by omega))
  have dv : 4∣2^w := pow_dvd_pow 2 wide
  omega

theorem hyssop_rows (H : GingerRecord e d j h u g m q k)
    (range : u=a+r) (cap : g+13≤a)
    (high : 2^a<q) (main : 2^a*t≤q+2^a) (small : c≤15)
    (cl : c≤2^L) (mid : m+L≤a+20)
    (res : c*t%4=2) (eq : q+c*t ≡ 3 [MOD 2^r]) : c*t=2 := by
  have ma : a<m := by
    by_contra! h
    exact (not_lt.mpr (Nat.pow_le_pow_right (by decide : 0<2) h)) (high.trans H.upper)
  have sc := H.scale
  have c4 : c≤2^4 := by omega
  obtain ⟨a1,a2,a3,a4⟩ := hyssop_table
  by_cases first : r≤24
  · exact hyssop_test H (by decide) (by decide) (by omega) (by omega)
      (hyssop_size H.upper high main c4 (by omega) res (by decide)) res eq a1
  by_cases second : r≤25
  · exact hyssop_test H (by decide) (by decide) (by omega) (by omega)
      (hyssop_size H.upper high main c4 (by omega) res (by decide)) res eq a2
  by_cases third : r≤36
  · exact hyssop_test H (by decide) (by decide) (by omega) (by omega)
      (hyssop_size H.upper high main c4 (by omega) res (by decide)) res eq a3
  exact hyssop_test H (by decide) (by decide) (by omega) (by omega)
    (hyssop_size H.upper high main cl mid res (by decide)) res eq a4

#print axioms hyssop_size
#print axioms hyssop_rows

end FiveSeedForest
