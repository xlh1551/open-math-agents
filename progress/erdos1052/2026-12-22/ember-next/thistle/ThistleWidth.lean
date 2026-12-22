import ThistleLimit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thistle_data (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) (cap : 4*p+g≤u)
    (lo : u<2*w) (ap : 0<A) (size : A≤2^p) :
    1<A ∧ ∃ l z, 3≤l ∧ l+4≤p ∧ 2^l∣A-1 ∧ d-1=2^l*z ∧ Odd z ∧
      l≤v ∧ v≤l+1 ∧ 3*l<m := by
  have large : 1<A := by
    by_contra! tiny
    have eq : A=1 := by omega
    subst A
    exact thistle_unit H T (by omega)
  have gap := H.gap
  have width := T.width
  obtain ⟨l,z,lp,lt,dv,eq,odd⟩ := thistle_prefix H T large size (by omega)
  have range := thistle_range H T (by have := H.room;omega : l+3≤j) (by omega) eq odd
  exact ⟨large,l,z,lp,lt,dv,eq,odd,range.1,range.2,
    thistle_limit H T large size cap dv lt range.1⟩

theorem thistle_width (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (ap : 0<A) (size : A≤2^p) (res : d ≡ A [MOD 2^w] ∨ 2^w∣d+A) :
    let j := bayWidth d
    let u := e-2*j
    let g := e+4-4*bayHeight d
    u<2*w → w≤u → 4*p+g≤u →
      1<A ∧ j%4=1 ∧ 8*w+g+12≤5*u ∧ 12*w≤7*u+g+4 ∧ 5*w+2≤3*u := by
  intro j u g lo hi cap
  obtain ⟨m,q,H⟩ := sweetpea_data bad side
  rcases res with md|dv
  · obtain ⟨n,X,v,L,Y,T⟩ := tamarisk_label H cap lo hi ap size md
    obtain ⟨large,l,z,_,lt,_,_,_,_,high,lim⟩ := thistle_data H T cap lo ap size
    refine ⟨large,tamarisk_phase H T,?_⟩
    have tm := T.time
    have wn := T.width
    have sc := H.scale
    change 2*n=u+v at tm
    change 2*m=u+g at sc
    omega
  exact False.elim ((sweetpea_bound H lo hi dv size).1.not_ge cap)

#print axioms thistle_data
#print axioms thistle_width

end FiveSeedForest
