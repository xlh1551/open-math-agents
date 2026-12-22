import YamTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem yam_conflict (eq : x+z^3=2*W*(p+1))
    (av : 2^v=16*b) (ot : t%8=7) (zv : z=1+2^v*t) (wv : W=2^v*(8*k)) :
    x/2^v%8=2 := by
  let f := 3*t+3*2^v*t^2+(2^v)^2*t^3
  have split : x+1+2^v*f=2^v*(16*(k*(p+1))) := by
    calc
      _ = x+z^3 := by rw [zv];unfold f;ring
      _ = _ := by rw [eq,wv];ring
  have dv : 2^v∣x+1 := (Nat.dvd_add_right (dvd_mul_right _ f)).mp
    (by rw [add_comm,split];exact dvd_mul_right _ _)
  obtain ⟨n,id⟩ := dv
  rw [id,←mul_add] at split
  have sum := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^v) split
  have read := yam_divide (by positivity) id
  have rem : f=3*t+16*(3*b*t^2+16*b^2*t^3) := by unfold f;rw [av];ring
  omega

theorem yam_large (H : Yam d j h m q) (val : q=2^(m-2)+z)
    (odd : z%2=1) (big : 1<z) : 2^(m-2)<z^4 := by
  by_contra! close
  have zp : 0<z := by omega
  have wp : 0<2^(m-2) := by positivity
  have cube : z^3≤2*2^(m-2) := (Nat.pow_le_pow_right zp (by decide : 3≤4)).trans
    (by omega)
  obtain ⟨p,Y,ip,iy,he,sum,pv⟩ := yam_second H.toWaterlily val odd cube
  obtain ⟨v,t,b,k,av,ot,zv,wv⟩ := yam_split iy odd big he rfl close
  have seven := yam_tail ip sum av ot zv wv
  have nv := (xylosma_interval wp zp cube (N:=8*(2^(m-2))^2+4*2^(m-2)*z-z^2) rfl).1
  obtain ⟨i,eq⟩ := yam_next H val zp close nv pv
  apply iris_forbidden H.legal (i+v)
  rw [pow_add,←Nat.div_div_eq_div_mul]
  exact yam_conflict eq av seven zv wv

#print axioms yam_conflict
#print axioms yam_large

end FiveSeedForest
