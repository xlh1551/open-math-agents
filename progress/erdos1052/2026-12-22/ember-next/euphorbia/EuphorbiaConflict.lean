import EuphorbiaCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem euphorbia_conflict (ix : Ivy x) (iy : Ivy Y) (co : s%2=1)
    (kr : k%4=3) (xv : x+s ≡ 2^k [MOD 2^(k+1)])
    (yv : 2^(k+1)∣Y/2^L+1+s) : False := by
  let y := Y/2^L
  have ymd : y+1+s ≡ 0 [MOD 2^(k+1)] := yv.modEq_zero_nat
  have he : 2∣y+1+s := ((dvd_pow_self 2 (show k+1≠0 by omega)).trans yv)
  have md : x+1 ≡ y+2+2^k [MOD 2^(k+1)] := by
    apply Nat.ModEq.add_right_cancel' s
    rw [add_right_comm x,show y+2+2^k+s=y+1+s+(2^k+1) by omega]
    exact (xv.add_right 1).trans (by simpa only [zero_add] using ymd.symm.add_right (2^k+1))
  obtain ⟨i,c,odd,id⟩ := Nat.exists_eq_two_pow_mul_odd (by simp : y+2≠0)
  have ce := Nat.odd_iff.mp odd
  have ip : 1 ≤ i := by
    by_contra! sm
    rw [show i=0 by omega,pow_zero,one_mul] at id
    omega
  have low : y+2 ≡ 2^i [MOD 2^(i+1)] := by rw [id];exact borage_low ce
  have ir := delphinium_run iy ip (v:=L) low
  have ne : i≠k := by omega
  rcases lt_or_gt_of_ne ne with lt|lt
  · have small := md.of_dvd (pow_dvd_pow 2 (show i+1≤k+1 by omega))
    have r := low.add (borage_zero lt)
    rw [add_zero] at r
    have := aconite_ones ix (small.trans r)
    omega
  have zero : y+2 ≡ 0 [MOD 2^(k+1)] := by
    rw [id];exact (dvd_mul_of_dvd_left (pow_dvd_pow 2 lt) c).modEq_zero_nat
  have r := zero.add_right (2^k)
  rw [zero_add] at r
  have := aconite_ones ix (md.trans r)
  omega

#print axioms euphorbia_conflict

end FiveSeedForest
