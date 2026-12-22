import JoyweedSetup

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem joyweed_first (H : Joyweed d Y w u v L s i f r x p) : p%4=0 ∧ p < i ∧ p<r := by
  have pe := H.pe
  have ir := H.ir
  have rr := H.rr
  have rv := H.cut.rv
  have a := gal_sub (gal_pow p) (gal_scale_unit (gal_unit _ H.of') i) (by omega)
  have b := gal_sub a (gal_pow r) (by omega)
  have h := gal_down b (joyweed_low H) (by omega)
  have := gal_word H.cut.ix h
  omega

theorem joyweed_split (H : Joyweed d Y w u v L s i f r x p) (ip : p<t) (ti : t ≤ i) (tr : t≤r) :
    ∃ y, Ivy y ∧ (x:ℤ)+1=2^p+2^t*(y:ℤ) := by
  have rv := H.cut.rv
  have md := gal_reduce (joyweed_low H) (by omega : t≤v)
  have zero := gal_zero (gal_scale_unit (gal_unit _ H.of') i) ti
  have hit := md.trans ((zero.sub_left (2^p)).sub (gal_zero (gal_pow r) tr))
  rw [sub_zero,sub_zero] at hit
  have nx : x+1 ≡ 2^p [MOD 2^t] := by
    rw [←Int.natCast_modEq_iff]
    push_cast
    exact hit
  obtain ⟨y,iy,eq⟩ := helio_cut H.cut.ix (by omega)
    (Nat.one_le_pow _ _ (by decide : 0<2)) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : p≤t-1)) nx
  exact ⟨y,iy,by exact_mod_cast eq⟩

theorem joyweed_small (H : Joyweed d Y w u v L s i f r x p) (lt : i < r) : False := by
  have rv := H.cut.rv
  have ir := H.ir
  have rr := H.rr
  have iw := H.iw
  have vl := H.vl
  obtain ⟨_,pi,_⟩ := joyweed_first H
  obtain ⟨y,iy,eq⟩ := joyweed_split H pi le_rfl lt.le
  have md := joyweed_low H
  rw [eq] at md
  have hit : (y:ℤ)+f ≡ -(2^(r-i)) [ZMOD 2^(v-i)] := by
    refine gal_divide (k:=i) (w:=v) ?_ (by omega)
    have rv' : (2:ℤ)^r=2^i*2^(r-i) := by rw [←pow_add,Nat.add_sub_of_le lt.le]
    rw [rv'] at md
    convert md.add_right (2^i*(f:ℤ)-2^p) using 1 <;> ring
  have h := gal_down (gal_neg (gal_pow (r-i))) hit (by omega)
  have := gal_ends iy H.iy H.of' H.yf (by omega) h
  omega

#print axioms joyweed_first
#print axioms joyweed_split
#print axioms joyweed_small

end FiveSeedForest
