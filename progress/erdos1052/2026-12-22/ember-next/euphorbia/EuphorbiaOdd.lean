import EuphorbiaRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem euphorbia_odd (data : Delphinium D Y w u z) (val : z=1+2^v+2^L*s)
    (vp : 4≤v) (vl : v<L) (lw : 2*L<w) (lr : L%4=1) (co : s%2=1)
    (_va : v≤a) (ar : a%4=0) (al : a<L) (lb : L<a+v)
    (sum : 2^a+1=(1+2^v)*H) : False := by
  have room := data.room
  have ap : 1≤a := by omega
  have hp : 0<H := by
    by_contra! no
    rw [show H=0 by omega,mul_zero] at sum
    exact Nat.succ_ne_zero _ sum
  have high : 16≤2^v := Nat.pow_le_pow_right (by decide : 0<2) vp
  have hs : 2*H<2^a := by nlinarith only [sum,Nat.mul_le_mul_right H high,hp]
  apply euphorbia_odd_run data.legal ap al ar lr hp hs
  have root := delphinium_root data val vl lw (r:=L+1) (by omega) (by omega)
  have low := borage_low (k:=L) co
  have div : (1+2^v)*2^a ≡ 2^a [MOD 2^(L+1)] := by
    rw [add_mul,one_mul,←pow_add]
    simpa only [add_zero] using (borage_zero (show L<v+a by omega)).add_left (2^a)
  have md := root.add div
  rw [←mul_add,add_comm (1:ℕ) (2^a),sum] at md
  have odd : Odd (1+2^v) := Nat.odd_iff.mpr (by
    have := dvd_pow_self 2 (by omega : v≠0);omega)
  have hit := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right _).symm md
  rw [add_right_comm (D+1)] at hit
  exact (low.symm.add_left _).trans hit

#print axioms euphorbia_odd

end FiveSeedForest
