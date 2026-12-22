import VeronicaResonance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c : ℤ}

theorem veronica_separation (H : GingerRecord e d j h u g m q k)
    (near : u≤a+1) (diff : A*2^u≠C*k*2^a)
    (rep : (A:ℤ)*e=C*2^a+c) :
    2^u≤((A:ℤ)*(2^u-e*k)+c*k).natAbs := by
  have eq : (A:ℤ)*(2^u-e*k)+c*k=((A*2^u:ℕ):ℤ)-((C*k*2^a:ℕ):ℤ) := by
    push_cast
    linear_combination -(k:ℤ)*rep
  rw [eq]
  have dv : 2^u∣C*k*2^a := (pow_dvd_pow _ near).trans (veronica_multiple H C)
  have hit : ((2^u:ℕ):ℤ)∣((A*2^u:ℕ):ℤ)-((C*k*2^a:ℕ):ℤ) :=
    dvd_sub (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)) (Int.natCast_dvd_natCast.mpr dv)
  have na := Int.natAbs_dvd_natAbs.mpr hit
  rw [Int.natAbs_natCast] at na
  exact Nat.le_of_dvd (by omega) na

theorem veronica_cut (E : ℤ) (es : E.natAbs<2^(m+1)) (ks : k<2^(L+3))
    (ac : A≤2^L) (co : c.natAbs≤2^L)
    (size : 2^u≤((A:ℤ)*E+c*k).natAbs) (scale : 2*m=u+g) (gp : 3≤g) :
    u≤2*L+g+2 := by
  have le := size.trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at le
  have p := Nat.mul_lt_mul_of_le_of_lt ac es (by positivity : 0<(2:ℕ)^L)
  have q := Nat.mul_lt_mul_of_le_of_lt co ks (by positivity : 0<(2:ℕ)^L)
  rw [←pow_add] at p q
  let B := max (L+m) (2*L+3)
  have a1 := Nat.pow_le_pow_right (by decide : 0<2) (by unfold B;omega : L+(m+1)≤B+1)
  have a2 := Nat.pow_le_pow_right (by decide : 0<2) (by unfold B;omega : L+(L+3)≤B)
  rw [pow_succ 2 B] at a1
  have up : 2^u<2^(B+2) := by rw [pow_add];omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp up
  unfold B at this
  omega

#print axioms veronica_separation
#print axioms veronica_cut

end FiveSeedForest
