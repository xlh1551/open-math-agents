import ZiziaLastCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Aconite (D Y p w u v t n z : ℕ) : Prop where
  legal : Ivy D
  even : D%2=0
  iy : Ivy Y
  ip : Ivy p
  vp : 4≤v
  vr : v%4=0
  tail : t%8=7
  form : z=1+2^v*t
  lo : 2^(n-1)<z
  hi : z<2^n
  size : v+3≤n
  room : 3*n≤w+3
  odd : u%2=1
  le : u≤w
  root : (D+1)*D+2^u ≡ (D+1)*(2^v*t) [MOD 2^w]
  high : 2^w∣Y+1+2^v*t
  next : p+1=4*2^w*Y+z^2

theorem aconite_size (vp : 4≤v) (tail : t%8=7) (val : z=1+2^v*t) (close : z^3≤2*2^w) :
    ∃ n : ℕ, 2^(n-1)<z ∧ z<2^n ∧ v+3≤n ∧ 3*n≤w+3 := by
  have lt : 2^(v+2)<z := by
    rw [pow_add]
    have := Nat.mul_le_mul_left (2^v) (show 4≤t by omega)
    omega
  have zp : 0<z := by omega
  let n := Nat.log 2 z+1
  have hi : z<2^n := Nat.lt_pow_succ_log_self (by decide) _
  have size := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lt.trans hi)
  have lo : 2^(n-1)<z := by
    have le : 2^(n-1)≤z := Nat.pow_log_le_self _ zp.ne'
    have dl := dvd_pow_self 2 (show n-1≠0 by omega)
    have dv := dvd_mul_of_dvd_left (dvd_pow_self 2 (show v≠0 by omega)) t
    omega
  have bound := (Nat.pow_lt_pow_left lo (by decide : 3≠0)).trans_le close
  rw [←pow_mul,←pow_succ'] at bound
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp bound
  exact ⟨n,lo,hi,by omega,by omega⟩

#print axioms aconite_size

end FiveSeedForest
