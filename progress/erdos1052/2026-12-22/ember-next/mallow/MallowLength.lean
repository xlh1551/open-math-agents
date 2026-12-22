import MallowPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mallow_length (big : 1<z) (oz : z%2=1) :
    ∃ n, 1≤n ∧ 2^(n-1)<z ∧ z<2^n := by
  let n := Nat.log 2 z
  have lo : 2^n≤z := Nat.pow_log_le_self 2 (by omega : z≠0)
  have hi : z<2^(n+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) z
  have np : n≠0 := by
    intro eq
    rw [eq] at hi
    norm_num at hi
    omega
  have := dvd_pow_self 2 np
  exact ⟨n+1,by omega,by rw [Nat.add_sub_cancel];omega,hi⟩

theorem mallow_odd (iy : Ivy Y) (ow : w%2=1) (oq : q%2=1)
    (val : q=2^w+z) (big : 1<z) (sm : z^2≤2^w)
    (sum : Y+z+2*2^w=2*2^h*2^w) :
    ∃ n, 5≤n ∧ 2^(n-1)<z ∧ z<2^n ∧ 2*n≤w+1 ∧ z%2=1 := by
  have dv := dvd_pow_self 2 (show w≠0 by omega)
  have oz : z%2=1 := by omega
  have dp : 2^4≤2^w := by
    have := (Nat.pow_le_pow_left (show 3≤z by omega) 2).trans sm
    by_contra! no
    have small := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp no
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w≤3)
    omega
  have dw : 16∣2^w := pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp dp)
  have more := dw.trans (dvd_mul_left (2^w) (2*2^h))
  have hy := yam_odd iy (by omega)
  obtain ⟨n,np,lo,hi⟩ := mallow_length big oz
  have limit : 2^4<2^n := by omega
  have len := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp limit
  have size := (Nat.pow_lt_pow_left lo (by decide : 2≠0)).trans_le sm
  rw [←pow_mul] at size
  have deep := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp size
  exact ⟨n,len,lo,hi,by omega,oz⟩

#print axioms mallow_length
#print axioms mallow_odd

end FiveSeedForest
