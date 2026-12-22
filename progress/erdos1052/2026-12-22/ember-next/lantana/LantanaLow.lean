import LantanaHigh

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_low (legal : Ivy (d-1)) (L : ℕ) (pos : 1≤L)
    (hit : d ≡ 1+2^(L+2)*(2^L-1) [MOD 2^(L+2+(L+2))]) : L%4=0 := by
  let V := 2^(L+2)
  have vp : 0<V := by unfold V;positivity
  have lt : 2^L<V := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  have lp : 1<2^L := one_lt_pow₀ (by decide) (by omega)
  have sm : 1+V*(2^L-1)<V*V := by
    have := Nat.mul_le_mul_left V (show 2^L-1+1≤V by omega)
    rw [mul_add,mul_one] at this
    omega
  rw [pow_add 2 (L+2)] at hit
  change d%(V*V)=(1+V*(2^L-1))%(V*V) at hit
  rw [Nat.mod_eq_of_lt sm] at hit
  let y := d/(V*V)
  have eq : d=1+V*(2^L-1)+(V*V)*y := by
    have := Nat.mod_add_div d (V*V)
    rw [hit] at this
    exact this.symm
  have cut : (d-1)/2^(L+1)+2=2^(L+1)*(2*(2*y)+1) := by
    have link : d-1=V*(2^L-1+V*y) := by rw [eq,add_assoc,Nat.add_sub_cancel_left,mul_assoc,←mul_add]
    rw [link,show V=2^(L+1)*2 by unfold V;rw [pow_succ],mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
    rw [pow_succ]
    nlinarith only [Nat.sub_add_cancel (show 1≤2^L by omega)]
  exact lantana_run legal cut

#print axioms lantana_low

end FiveSeedForest
