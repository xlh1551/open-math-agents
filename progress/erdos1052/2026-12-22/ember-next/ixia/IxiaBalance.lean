import IxiaOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ixia_balance (H : Ixia d Y w u v L s i f) (eq : u=L)
    (cut : Helio d (L+min i v) v r x) :
    (x:ℤ)+2^r ≡ -(2^(i-min i v)*(f:ℤ)+2^(v-min i v)*s) [ZMOD 2^v] := by
  let p := min i v
  let a : ℤ := 1+2^v
  let Z : ℤ := 2^(i-p)*(f:ℤ)+2^(v-p)*s
  have vp := H.vp
  have vl := H.vl
  have md := ixia_equal H eq
  have val : 2^i*(f:ℤ)+2^v*s=2^p*Z := by
    unfold Z
    rw [mul_add,←mul_assoc,←mul_assoc,←pow_add,←pow_add,
      Nat.add_sub_of_le (min_le_left _ _),Nat.add_sub_of_le (min_le_right _ _)]
  rw [cut.eq,val] at md
  have h : (a-2^L*(d:ℤ))*(a*x+2^r) ≡ -((d:ℤ)*Z) [ZMOD 2^v] := by
    refine gal_divide (k:=L+p) (w:=w) ?_ (by unfold p;have := H.iw;omega)
    unfold a
    convert md using 1 <;> simp only [p,pow_add] <;> ring
  have da := gal_one v (le_refl v)
  have db := (gal_zero (gal_pow L) vl.le).mul_right (d:ℤ)
  have dc := ixia_dmod (ixia_tie H eq) (by omega)
  have left := (da.sub db).mul ((da.mul_right (x:ℤ)).add_right (2^r))
  have right := (dc.mul_right Z).neg
  simp only [zero_mul,sub_zero,one_mul] at left right
  exact left.symm.trans (h.trans right)

theorem ixia_equal_small (H : Ixia d Y w u v L s i f) (eq : u=L) (lt : i < v)
    (cut : Helio d (L+min i v) v r x) : False := by
  have br := cut.br
  have rp := cut.rp
  have rv := cut.rv
  have lr := H.lr
  have ir := H.ir
  have vr := H.vr
  have md := ixia_balance H eq cut
  rw [min_eq_left lt.le,Nat.sub_self,pow_zero,one_mul] at md
  have h : (x:ℤ)+f ≡ -(2^(v-i)*(s:ℤ)+2^r) [ZMOD 2^v] := by
    convert md.add_right ((f:ℤ)-2^r) using 1 <;> ring
  have ord := gal_down (gal_neg (gal_add (gal_scale_unit (gal_unit _ H.os) (v-i))
    (gal_pow r) (by omega))) h (by omega)
  have bad := gal_ends cut.ix H.iy H.of' H.yf (by have iw := H.iw;have vl := H.vl;omega) ord
  omega

#print axioms ixia_balance
#print axioms ixia_equal_small

end FiveSeedForest
