import TracheliumCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tcl_finish (fac : e=p*r) (rp : r.Prime) (ml : 3≤m) (large : 2^A≤p)
    (mz : m+1≤64*m^2) (mn : m≤A+K) (gap : r=m*p+g) (gp : g≤p)
    (le : u≤U) (ou : u%2=1) (hh : H=2^((u+1)/2)) (tt : T=2^((m+g-1)/2))
    (hp : H≤p) (td : T≤p) (small : 16*q^2<2^u*(p*r)) (hv : v<A+K+1) (hc : c<2)
    (geq : tclGap (A+K) m u v c=g) (ceq : tclSide u c=C) (slack : C*T^2=2^(A+K-v))
    (hx : x<2) (hy : y<2)
    (zero : a=0 ∨ b=0) (sg : E=2*H*T ∧ F=0 ∨ E=0 ∧ F=2*H*T)
    (eq : q+E+8*p*b=1+2^u+2*C*T^2+F+8*p*a)
    (info : 0<tthDelta m g C H T a b x y ∧ tthDelta m g C H T a b x y<2^(5*m*A) ∧
      r∣tthDelta m g C H T a b x y) : e∈tclAll A K U := by
  have hl := tcl_index large mz mn gap gp le ou hh hp td small slack zero sg eq
  obtain ⟨i,hi,da,db⟩ := qsn_bit (v:=max a b) (x:=a) (y:=b) (by omega)
  have pr := Nat.le_mul_of_pos_left p (by omega : 0<m)
  have hit := sld_mem_factors (m:=m) (A:=A) rp (by omega) info.2.2 info.1 info.2.1
  have ueq : 2*(u/2)+1=u := by omega
  refine mem_biUnion.mpr ⟨m,mem_range.mpr (by omega),?_⟩
  refine mem_biUnion.mpr ⟨v,mem_range.mpr hv,mem_biUnion.mpr ⟨(u/2,c,i,x,y,max a b),?_,?_⟩⟩
  · unfold tclCodes
    simp only [mem_product,mem_range]
    exact ⟨by omega,hc,hi,hx,hy,hl⟩
  unfold tclRow
  simp only [ueq,tclValue,geq,ceq,←hh,←tt,da,db]
  refine mem_image.mpr ⟨r,hit,?_⟩
  rw [show r-g=m*p by omega,Nat.mul_div_cancel_left _ (by omega : 0<m),←fac]

#print axioms tcl_finish

end FiveSeedForest
