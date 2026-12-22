import JoyweedSplit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem joyweed_square (od : d%2=1) (dm : (d:ℤ) ≡ 1 [ZMOD 2^v]) :
    (d:ℤ)^2 ≡ 1 [ZMOD 2^(v+1)] := by
  have h : (d:ℤ)+1 ≡ 0 [ZMOD 2] := by
    have odd := gal_unit d od
    unfold GalVal at odd
    change (d:ℤ) ≡ 1 [ZMOD 2] at odd
    have eq := odd.add_right 1
    exact eq.trans (by decide)
  apply Int.ModEq.add_right_cancel' (-1)
  rw [show (d:ℤ)^2+ (-1)=((d:ℤ)-1)*((d:ℤ)+1) by ring,show (1:ℤ)+ (-1)=0 by decide,pow_succ (2:ℤ) v]
  apply Int.modEq_zero_iff_dvd.mpr
  exact mul_dvd_mul (Int.modEq_zero_iff_dvd.mp (by simpa only [sub_self] using dm.sub_right 1))
    (Int.modEq_zero_iff_dvd.mp h)

theorem joyweed_delta (od : d%2=1) (dm : (d:ℤ) ≡ 1 [ZMOD 2^v]) :
    GalVal v ((d:ℤ)^2-(1+2^v)) ∧ GalVal v ((d:ℤ)^2-1+2^v) := by
  have h := joyweed_square od dm
  constructor
  · refine gal_down (gal_neg (gal_pow v)) ?_ (by omega : v<v+1)
    convert h.sub_right (1+2^v) using 1
    ring
  refine gal_down (gal_pow v) ?_ (by omega : v<v+1)
  simpa only [sub_self,zero_add] using (h.sub_right 1).add_right (2^v)

theorem joyweed_mul (vp : 4≤v) : GalVal 0 (1+2^v) := by
  unfold GalVal
  simpa only [pow_zero] using gal_one v (by omega : 0+1≤v)

#print axioms joyweed_square
#print axioms joyweed_delta
#print axioms joyweed_mul

end FiveSeedForest
