import MyrtleSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem myrtle_exclude (near : p<r) (pp : 0<p) (op : Odd p)
    (res : (p*r)%6=1) (gap : r=p+g) (dg : 6∣g)
    (ou : u%2=1) (ct : C=2^c) (cu : c≤u) (alt : C=1 ∨ C=2^u)
    (tt : (2^g)^2≤2*p) (cp : C*2^g≤2*p)
    (window : 2^u*(2^g)^3≤2*p^2) (small : 16*q^2<2^u*(p*r))
    (one : q+2^(g/2+(u+3)/2) ≡ 1+2^u+2*C*2^g [MOD p])
    (two : 2^g*q+2^(g/2+(u+3)/2) ≡ 2^g*(1+2^u)+2*C [MOD r]) : False := by
  let A := 2^(min c g)
  let T := 2^g
  let B := 2^u
  let X := 2^(g/2+(u+3)/2)
  have gg : 6≤g := by omega
  obtain ⟨tp,gt,ot,ox,xt,sq,cr,at',ac,ax,lift⟩ :=
    myrtle_size ou gg (by omega) ct cu tt cp
  obtain ⟨qt,prod⟩ := myrtle_product near.le sq (myrtle_g (by omega)) small window
  have br : 1≤B := show 0<2^u by positivity
  have ap : 1≤A := show 0<2^(min c g) by positivity
  obtain ⟨lo,hi⟩ := myrtle_bounds near pp tp gt br cr ap qt prod sq lift
  have main := myrtle_combine gap one two
  have three := myrtle_mod3 (q:=q) (C:=C) (X:=X) (B:=B) gap dg (rfl : T=2^g)
  have even := myrtle_even (q:=q) (r:=r) (p:=p) (B:=B) (show 2∣g by omega) at' ac ax
  have eq := myrtle_lift res (rfl : A=2^(min c g)) main three even lo hi
  rcases alt with low|high
  · rw [low] at eq
    exact myrtle_lower ot ox op eq
  rw [high] at eq
  exact (myrtle_upper near.le (by positivity) (pp.trans near) tp qt xt).ne eq

#print axioms myrtle_exclude

end FiveSeedForest
