import SpireaSigned

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spirea_lower (bad : PoppyBad e d) (L : PeonyLower e d (bayWidth d) h u q)
    (same : h=bayHeight d) (grade : g+4*h=e+4) :
    146*u<e ∧ 2*u^2<(3*e+u)*g ∧ 3*u≤bayWidth d := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have data := (iris_candidate D free).resolve_left fail.not_ge
  have split := L.split
  have dist : elmDistance (padicValNat 2 n) (2*bayWidth d)=u := by unfold elmDistance;omega
  have gap : padicValNat 2 n+4-4*bayHeight d=g := by omega
  have near := data.2.1
  have bound := data.2.2.1
  rw [dist] at near
  rw [dist,gap] at bound
  exact ⟨near,bound,by omega⟩

theorem spirea_ginger (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) (bayHeight d) u g m q k) (odd : Odd t)
    (split : u=2*w+t) (gap : g+t+3≤w) {Q : ℤ} (md : (q:ℤ) ≡ Q [ZMOD 2^w]) :
    Odd Q.natAbs ∧ 1<Q.natAbs := by
  have L := H.witness.lower
  have room := (spirea_lower bad L rfl H.grade).2.2
  exact spirea_signed (wattle_ivy H.witness.path) (by have := L.big;omega)
    odd L.main split H.scale H.upper (by omega) gap H.oq md

#print axioms spirea_lower
#print axioms spirea_ginger

end FiveSeedForest
