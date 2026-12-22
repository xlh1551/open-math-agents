import JoyweedCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kunzea_bit (cut : Helio d u v r x) (od : d%2=1) (tp : 2≤t) (pw : 2≤w)
    (hit : (1+2^v)*(x:ℤ)+2^r ≡ (d:ℤ)^2-2^t*s*d [ZMOD 2^w]) : r=1 := by
  have rp := cut.rp
  have vp := cut.vp
  by_contra! no
  have md := gal_reduce hit pw
  have dm : (d:ℤ) ≡ 1 [ZMOD 2^1] := gal_unit d od
  have sqr := joyweed_square od dm
  have hx := ((gal_one v (by omega : 2≤v)).mul_right (x:ℤ)).add
    (gal_zero (gal_pow r) (by omega))
  have hz := ((gal_zero (gal_pow t) tp).mul_right (s:ℤ)).mul_right (d:ℤ)
  have eq := hx.symm.trans (md.trans (sqr.sub hz))
  simp only [zero_mul,one_mul,add_zero,sub_zero] at eq
  have ord : GalVal 1 ((x:ℤ)+1) := by
    unfold GalVal
    exact eq.add_right 1
  have := gal_word cut.ix ord
  omega

structure Kunzea (d Y w u v L s i f x t : ℕ) : Prop extends Ixia d Y w u v L s i f where
  cut : Helio d u v 1 x
  ur : u%4=3
  tr : t%4=2
  lt : L=u+t
  room : u+2*t<w-u
  ord : GalVal u ((1+2^v)*(d:ℤ)-1)
  hit : (1+2^v)*(x:ℤ)+2 ≡ (d:ℤ)^2-2^t*s*d [ZMOD 2^(w-u)]

theorem kunzea_setup (H : Ixia d Y w u v L s i f) :
    ∃ x t, Kunzea d Y w u v L s i f x t := by
  have lt := joyweed_early H
  have lr := H.lr
  have ou := H.ou
  have iw := H.iw
  have ord := ixia_unequal H lt.ne
  rw [min_eq_left lt.le] at ord
  obtain ⟨r,x,cut⟩ := ixia_place H (by omega) ord
  have br := cut.br
  have hit : (1+2^v)*(x:ℤ)+2^r ≡ (d:ℤ)^2-2^(L-u)*s*d [ZMOD 2^(w-u)] := by
    have md := H.base
    rw [cut.eq,show (2:ℤ)^L=2^u*2^(L-u) by rw [←pow_add,Nat.add_sub_of_le lt.le]] at md
    refine gal_divide (k:=u) (w:=w) ?_ (by omega)
    convert md using 1
    ring
  have one := kunzea_bit cut H.od (by omega) (by omega) hit
  subst r
  rw [pow_one] at hit
  exact ⟨x,L-u,H,cut,by omega,by omega,by omega,by omega,ord,hit⟩

#print axioms kunzea_bit
#print axioms kunzea_setup

end FiveSeedForest
