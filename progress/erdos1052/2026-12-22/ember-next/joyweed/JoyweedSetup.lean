import IxiaEqual

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Joyweed (d Y w u v L s i f r x p : ℕ) : Prop extends Ixia d Y w u v L s i f where
  cut : Helio d L v r x
  rr : r%4=3
  pp : 0<p
  pe : p%2=0
  ll : 2*v<L
  ord : GalVal L ((1+2^v)*(d:ℤ)-1)
  dm : (d:ℤ) ≡ 1 [ZMOD 2^v]
  hit : (1+2^v)*(x:ℤ)+2^r ≡ 2^p*(d:ℤ)^2-(s:ℤ)*d [ZMOD 2^(w-L)]

theorem joyweed_setup (H : Ixia d Y w u v L s i f) (late : L<u) :
    ∃ r x p, Joyweed d Y w u v L s i f r x p := by
  have lr := H.lr
  have ou := H.ou
  have vl := H.vl
  have iw := H.iw
  have ord := ixia_unequal H late.ne'
  rw [min_eq_right late.le] at ord
  obtain ⟨r,x,cut⟩ := ixia_place H (by omega) ord
  have br := cut.br
  refine ⟨r,x,u-L,H,cut,by omega,by omega,by omega,cut.high vl,ord,ixia_dmod ord vl.le,?_⟩
  have md := H.base
  rw [cut.eq] at md
  refine gal_divide (k:=L) (w:=w) ?_ (by omega)
  have shift : (2:ℤ)^u=2^L*2^(u-L) := by rw [←pow_add,Nat.add_sub_of_le late.le]
  rw [shift] at md
  convert md using 1
  ring

theorem joyweed_low (H : Joyweed d Y w u v L s i f r x p) :
    (x:ℤ)+1 ≡ 2^p-2^i*(f:ℤ)-2^r [ZMOD 2^v] := by
  have vl := H.vl
  have iw := H.iw
  have md := gal_reduce H.hit (by omega : v≤w-L)
  have ar := (gal_one v (le_refl v)).mul_right (x:ℤ)
  have rhs := ((H.dm.pow 2).mul_left (2^p)).sub (H.dm.mul_left (s:ℤ))
  rw [one_mul] at ar
  have eq := (ar.add_right (2^r)).symm.trans (md.trans rhs)
  rw [H.sv] at eq
  convert eq.add_right (1-2^r) using 1 <;> ring

#print axioms joyweed_setup
#print axioms joyweed_low

end FiveSeedForest
