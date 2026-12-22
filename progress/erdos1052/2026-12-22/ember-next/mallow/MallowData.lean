import MallowComplement

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Mallow (x z T n : ℕ) : Prop where
  np : 6≤n
  en : n%2=0
  ox : x%2=1
  xm : x%15=0
  xp : 0<x
  xh : 2*x<2^n
  sum : x+z=2^n
  left : 4*2^n*T<2*z^2
  right : 2*z^2<4*2^n*T+5*2^n
  hx : Lilac x n
  ht : Lilac T n

theorem mallow_data (bad : PoppyBad e d)
    (H : EustData e d f b (bayWidth d) (bayHeight d) u t m q)
    (sm : (q-2^(m-2))^2≤2^(m-2)) :
    ∃ x T n, Mallow x (q-2^(m-2)) T n := by
  let w := m-2
  let z := q-2^w
  have data := waterlily_upper bad H
  have low := data.low
  have val : q=2^w+z := (Nat.add_sub_of_le low.le).symm
  have big : 1<z := by
    by_contra! no
    have h := Nat.pow_le_pow_left no 3
    have bnd := celandine_upper bad H
    have pos : 0<2^w := by positivity
    change 2*2^w<z^3 at bnd
    omega
  obtain ⟨Y,iy,sum⟩ := fuchsia_read data val (by omega) sm
  have wm : m=w+2 := by unfold w;have := data.high;omega
  have ow := mallow_phase H data.phase wm iy val sum
  have oq := H.high.oq
  obtain ⟨n,np,lo,hi,room,oz⟩ := mallow_odd iy ow oq val big sm sum
  obtain ⟨len,en,xm,hx⟩ := mallow_complement iy data.phase ow np lo hi room sum
  obtain ⟨T,ht,l,r⟩ := lilac_second data rfl len room ow oq val (by omega) hi sm iy sum
  have dv := dvd_pow_self 2 (show n≠0 by omega)
  have pp : 2^n=2^(n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  exact ⟨2^n-z,T,n,len,en,by omega,xm,by omega,by omega,Nat.sub_add_cancel hi.le,l,r,hx,ht⟩

#print axioms mallow_data

end FiveSeedForest
