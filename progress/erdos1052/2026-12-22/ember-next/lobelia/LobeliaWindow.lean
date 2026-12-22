import LobeliaDescent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lb_window (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (near : (4*e+u)*g≤3*u^2)
    (cut : w=bayWidth d%u) (mid : u≤4*min w (u-w)) :
    LbPhase (bayWidth d) u (bayWidth d/u) w := by
  subst w
  have large := jb_large bad dist gap near
  obtain ⟨_,_,_,_,_,more⟩ := hb_data bad dist gap
  obtain ⟨_,k,q,_,_,_,_,_,_,_,P,_⟩ := more (by omega)
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have res := D.residue
  exact lb_sweet P (Nat.odd_iff.mpr (by omega)) (lantana_near D free fail) large near mid

theorem lb_left (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (cut : w=bayWidth d%u)
    (lo : u≤4*w) (hi : 2*w≤u) : 3*u^2<(4*e+u)*g := by
  by_contra! near
  have := (lb_window bad dist gap near cut (by omega)).1
  omega

theorem lb_phase (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (cut : w=bayWidth d%u) (mid : u≤4*min w (u-w))
    (off : bayWidth d%4≠3 ∨ (bayWidth d/u)%6≠5) : 3*u^2<(4*e+u)*g := by
  by_contra! near
  obtain ⟨_,_,a,b,_⟩ := lb_window bad dist gap near cut mid
  omega

#print axioms lb_window
#print axioms lb_left
#print axioms lb_phase

end FiveSeedForest
