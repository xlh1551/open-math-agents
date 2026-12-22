import AconiteRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem aconite_square (lz : L+z=N) (left : 3*K≤2*L) (right : L<2*K) (sm : 2*L<N) (big : 1<K) :
    2*K*N<N^2-z^2+1 ∧ N^2-z^2+1≤2*(2*K*N) := by
  have id : N^2=z^2+(N+z)*L := by rw [←lz];ring
  rw [id,Nat.add_sub_cancel_left]
  constructor
  · nlinarith only [Nat.mul_le_mul_left N left, Nat.mul_le_mul_left L sm.le,
      Nat.mul_le_mul_left N (show K≤L by omega),congrArg (· * L) lz]
  · nlinarith only [Nat.mul_le_mul_left (N+z) right.le,
      Nat.mul_le_mul_left K (show z+1≤N by omega),big]

theorem aconite_gap (H : Aconite D Y p w u v t n z) (nu : n<u) :
    ∃ k : ℕ, 1≤k ∧ k+2≤n ∧ 2^k≤2^n-z ∧ 2^n-z<2*2^k ∧ 3*2^k≤2*(2^n-z) := by
  let L := 2^n-z
  have size := H.size
  have vp := H.vp
  have form := H.form
  have hi := H.hi
  have lo := H.lo
  have wl := H.le
  have high := H.high
  have nt := pow_dvd_pow 2 (show 2≤n by omega)
  have vt := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2≤v by omega)) t
  have big : 2≤L := by unfold L;omega
  let k := Nat.log 2 L
  have kp : 1≤k := (Nat.le_log_iff_pow_le (by decide : 1<2) (show L≠0 by omega)).mpr big
  have lb : 2^k≤L := Nat.pow_log_le_self _ (by omega)
  have ub : L<2*2^k := by rw [←pow_succ'];exact Nat.lt_pow_succ_log_self (by decide) _
  have pw : 2^n=2^(n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have kn : k+2≤n := by
    have lt : 2^k<2^(n-1) := by unfold L at lb;omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
    omega
  have sum : Y+2^n=L+(Y+1+2^v*t) := by unfold L;omega
  have dv := (pow_dvd_pow 2 (show n≤w by omega)).trans high
  obtain ⟨a,eq⟩ := dv
  have pos : 0<a := by
    by_contra! no
    rw [show a=0 by omega,mul_zero] at eq
    omega
  have := Nat.le_mul_of_pos_right (2^n) pos
  have id : Y=L+2^n*(a-1) := by rw [Nat.mul_sub,mul_one];omega
  have cut : 4*2^k∣2^n := by
    rw [show 4=2^2 by decide,←pow_add]
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨b,be⟩ := dvd_mul_of_dvd_left cut (a-1)
  rw [be] at id
  exact ⟨k,kp,kn,lb,ub,aconite_lead H.iy kp lb id⟩

#print axioms aconite_square
#print axioms aconite_gap

end FiveSeedForest
