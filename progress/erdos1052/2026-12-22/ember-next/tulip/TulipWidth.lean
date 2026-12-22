import TulipLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tulip_length (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) (S : TulipScale u g m p n v l a b c r)
    (size : A≤2^p) (large : 1<A) (cap : 4*p+g≤u)
    (dv : 2^l∣A-1) (eq : d-1=2^l*y) (oy : Odd y) : 17*n+3≤10*u := by
  have us := S.us
  have ns := S.ns
  have rp := S.rp
  have ap := S.ap
  have bp := S.bp
  have cp := S.cp
  have gp := H.gap
  by_cases short : 2*p<3*l
  · obtain ⟨z,t,zt,tt,ot,md,top⟩ := tulip_lower H T S size large short dv eq oy
    by_cases zero : r=0
    · have := tulip_compare top zt tt (show a≤b-1 by omega) (by omega)
      omega
    have one : r=1 := by omega
    subst r
    have big := tulip_parity H T S ot tt md
    have := tulip_compare top zt tt (show a≤b-4 by omega) (by omega)
    omega
  have ps := S.ps
  have ou := Nat.odd_iff.mp H.odd
  have phase := tamarisk_phase H T
  have split := H.lower.split
  have grade := H.grade
  have sc := H.scale
  have me : m%2=0 := by omega
  have lp := S.lp
  by_cases zero : r=0
  · omega
  have even : l%2=0 := by omega
  have extra : 6*l+5≤u := by
    by_contra! small
    have eq : u=6*l+3 := by omega
    have val : g=3 := by omega
    omega
  by_cases high : 8≤l
  · omega
  omega

theorem tulip_width (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (ap : 0<A) (size : A≤2^p) (res : d ≡ A [MOD 2^w] ∨ 2^w∣d+A) :
    let j := bayWidth d
    let u := e-2*j
    let g := e+4-4*bayHeight d
    u<2*w → w≤u → 4*p+g≤u → 17*w+3≤10*u := by
  intro j u g lo hi cap
  obtain ⟨m,q,H⟩ := sweetpea_data bad side
  rcases res with md|dv
  · obtain ⟨n,X,v,L,Y,T⟩ := tamarisk_label H cap lo hi ap size md
    obtain ⟨large,l,y,lp,lt,dv,eq,oy,low,high,lim⟩ := thistle_data H T cap lo ap size
    obtain ⟨a,b,c,r,S⟩ := tulip_scale H T cap lp lt low high lim
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 17 T.width) 3)
      (tulip_length H T S size large cap dv eq oy)
  exact False.elim ((sweetpea_bound H lo hi dv size).1.not_ge cap)

#print axioms tulip_length
#print axioms tulip_width

end FiveSeedForest
