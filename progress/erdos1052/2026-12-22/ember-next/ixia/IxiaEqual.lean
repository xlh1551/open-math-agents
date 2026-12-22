import IxiaBalance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ixia_equal_large (H : Ixia d Y w u v L s i f) (eq : u=L) (lt : v < i)
    (cut : Helio d (L+min i v) v r x) : False := by
  have br := cut.br
  have rv := cut.rv
  have lr := H.lr
  have ir := H.ir
  have vr := H.vr
  have md := ixia_balance H eq cut
  rw [min_eq_right lt.le,Nat.sub_self,pow_zero,one_mul] at md
  have sm : (s:ℤ) ≡ 1 [ZMOD 2^v] := by
    rw [H.sv]
    simpa only [add_zero] using
      (gal_zero (gal_scale_unit (gal_unit _ H.of') i) lt.le).add_left 1
  have both := md.trans (sm.add_left (2^(i-v)*(f:ℤ))).neg
  have h : (x:ℤ)+1 ≡ -(2^(i-v)*(f:ℤ)+2^r) [ZMOD 2^v] := by
    convert both.add_right (1-2^r) using 1 <;> ring
  have ord := gal_down (gal_neg (gal_add (gal_scale_unit (gal_unit _ H.of') (i-v))
    (gal_pow r) (by omega))) h (by omega)
  have := gal_word cut.ix ord
  omega

theorem ixia_no_equal (H : Ixia d Y w u v L s i f) : u≠L := by
  intro eq
  have ir := H.ir
  have vr := H.vr
  have lr := H.lr
  obtain ⟨r,x,cut⟩ := ixia_place H (by omega : (L+min i v)%4≠0) (ixia_tie H eq)
  rcases (by omega : i < v ∨ v < i) with lt|lt
  · exact ixia_equal_small H eq lt cut
  exact ixia_equal_large H eq lt cut

#print axioms ixia_equal_large
#print axioms ixia_no_equal

end FiveSeedForest
