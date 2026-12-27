import TithoniaMany

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tth_finish (fac : e=p*r) (rp : r.Prime) (ml : 3≤m) (large : 2^370≤p)
    (mz : m+1≤64*3^2) (gap : r=m*p+g) (gp : g≤p)
    (le : u≤256) (ou : u%2=1) (hh : H=2^((u+1)/2)) (tt : T=2^((m+g-1)/2))
    (td : T≤p) (small : 16*q^2<2^u*(p*r)) (hv : v<513)
    (geq : tthGap m u v=g) (ceq : tthSide u v=C) (slack : C*T^2=2^(512-v))
    (hx : x<tthWidth m) (hy : y<tthWidth m)
    (zero : a=0 ∨ b=0) (sg : E=2*H*T ∧ F=0 ∨ E=0 ∧ F=2*H*T)
    (eq : q+E+8*p*b=1+2^u+2*C*T^2+F+8*p*a)
    (info : 0<tthDelta m g C H T a b x y ∧ tthDelta m g C H T a b x y<2^(5*m*370) ∧
      r∣tthDelta m g C H T a b x y) : e∈tthTail m := by
  obtain ⟨ha,hb⟩ := tth_index large mz gap gp le ou hh td small slack zero sg eq
  obtain ⟨l,hl,da,db⟩ := tth_encode zero ha hb
  have pr := Nat.le_mul_of_pos_left p (by omega : 0<m)
  have hit := sld_mem_factors (m:=m) (A:=370) rp (by omega) info.2.2 info.1 info.2.1
  have ueq : 2*(u/2)+1=u := by omega
  refine mem_biUnion.mpr ⟨v,mem_range.mpr hv,mem_biUnion.mpr ⟨(u/2,x,y,l),?_,?_⟩⟩
  · unfold tthCodes
    simp only [mem_product,mem_range]
    exact ⟨by omega,hx,hy,hl⟩
  unfold tthRow
  simp only [ueq,tthValue,geq,ceq,←hh,←tt,da,db]
  refine mem_image.mpr ⟨r,hit,?_⟩
  rw [show r-g=m*p by omega,Nat.mul_div_cancel_left _ (by omega : 0<m),←fac]

#print axioms tth_finish

end FiveSeedForest
