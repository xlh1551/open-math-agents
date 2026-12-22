import FuchsiaNext

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure FuchsiaGap (D Y w u z v L s i f : ℕ) : Prop extends Fuchsia D Y w u z where
  vp : 4≤v
  vr : v%4=0
  vl : v<L
  lr : L%4=1
  lw : 2*L<w
  os : s%2=1
  val : z=1+2^v+2^L*s
  ir : i%4=1
  of' : f%2=1
  sv : s=1+2^i*f
  iw : 2*(L+i)<w
  ys : 2^(w-L)∣Y/2^L+1+s
  yf : 2^(w-(L+i))∣Y/2^(L+i)+1+f
  more : f=1 ∨ ∃ j c, j%4=1 ∧ c%2=1 ∧ f=1+2^j*c

theorem fuchsia_gap (H : Fuchsia D Y w u z) (vp : 4≤v) (vr : v%4=0)
    (vl : v<L) (lr : L%4=1) (lw : 2*L<w) (os : s%2=1)
    (val : z=1+2^v+2^L*s) :
    ∃ i f, FuchsiaGap D Y w u z v L s i f := by
  have many := fuchsia_not_one H vr lr val
  have ys := fuchsia_top H val vp vl lw
  have pos : 0<2^v := by positivity
  obtain ⟨i,f,ir,fo,sv,iw,hi,yf⟩ := fuchsia_next H (by omega : 2^L*s<z) ys os many
  refine ⟨i,f,H,vp,vr,vl,lr,lw,os,val,ir,fo,sv,iw,ys,yf,?_⟩
  by_cases one : f=1
  · exact Or.inl one
  obtain ⟨j,c,jr,co,fv,_⟩ := fuchsia_next H hi yf fo one
  exact Or.inr ⟨j,c,jr,co,fv⟩

theorem fuchsia_reduction (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (small : (q-2^(m-2))^2≤2^(m-2)) :
    ∃ Y v L s i f, FuchsiaGap (d-1) Y (m-2) u (q-2^(m-2)) v L s i f := by
  obtain ⟨Y,data⟩ := fuchsia_data bad H small
  obtain ⟨v,t,vp,vr,ot,vt,vw⟩ := fuchsia_odd data
  have many : t≠1 := by
    intro id
    rw [id,mul_one] at vt
    have base := waterlily_sweet bad H
    have := base.low
    exact delphinium_two base vp vw (by omega)
  obtain ⟨L,s,vl,lr,lw,os,val⟩ := fuchsia_bits data vt ot many vr
  exact ⟨Y,v,L,s,fuchsia_gap data vp vr vl lr lw os val⟩

#print axioms fuchsia_gap
#print axioms fuchsia_reduction

end FiveSeedForest
