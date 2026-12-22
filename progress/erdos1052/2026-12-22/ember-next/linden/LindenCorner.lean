import LindenCode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem linden_corner (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (base : 2^r=1+q*t) (wide : q≤2^r) (high : 4*r+14≤u)
    (room : r*(i+k+p)+w+263≤u)
    (ab : lindenColor f u r w i=lindenColor f u r w (i+k))
    (cd : lindenColor f u r w (i+p)=lindenColor f u r w (i+k+p)) :
    LindenCorner q u r t w i k p := by
  have odd := beech_odd eq (by omega)
  have cut := room
  simp only [mul_add r] at cut
  have h0 : r*i+w+263≤u := by omega
  have h1 : r*(i+k)+w+263≤u := by rw [mul_add];omega
  have h2 : r*(i+p)+w+263≤u := by rw [mul_add];omega
  obtain ⟨z,zl,zh,zc⟩ := linden_read nine eq wide high h0
  obtain ⟨x,xl,xh,xc⟩ := linden_read nine eq wide high h1
  obtain ⟨y,yl,yh,yc⟩ := linden_read nine eq wide high h2
  obtain ⟨v,vl,vh,vc⟩ := linden_read nine eq wide high room
  have pos0 := (linden_span h0).2
  have pos1 := (linden_span h1).2
  have pos2 := (linden_span h2).2
  have pos3 := (linden_span room).2
  simp only [mul_add r] at pos1 pos2 pos3
  refine ⟨x+y,z+v,z,zc,?_,?_⟩
  · have s1 := ivy_shift (s:=r*k) odd.pow zc xc (by omega)
    have s2 := ivy_shift (s:=r*p) odd.pow zc yc (by omega)
    have s3 := ivy_shift (s:=r*(k+p)) odd.pow zc vc (by rw [mul_add r k p];omega)
    exact ((Nat.ModEq.refl z).add s3).trans
      ((ivy_expand base k p z).trans ((s1.add s2).symm.add_right _))
  rw [ab] at zl zh
  rw [cd] at yl yh
  simp only [mul_add,mul_one] at zh xh yh vh
  unfold elmDistance
  omega

#print axioms linden_corner

end FiveSeedForest
