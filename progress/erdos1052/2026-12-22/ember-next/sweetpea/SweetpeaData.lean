import SweetpeaLength

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Sweetpea (e d j h u g m q : ℕ) : Prop where
  lower : PeonyLower e d j h u q
  legal : Ivy (d-1)
  eight : d%8=1
  odd : Odd u
  gap : 3≤g
  grade : g+4*h=e+4
  scale : 2*m=u+g
  upper : q<2^m
  room : 3*u≤j

theorem sweetpea_data (bad : PoppyBad e d) (side : 2*bayWidth d≤e) :
    let j := bayWidth d
    let h := bayHeight d
    ∃ m q, Sweetpea e d j h (e-2*j) (e+4-4*h) m q := by
  have keep := bad
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨q,C,m,H,eight,legal,odd,scale,upper⟩ := dill_data D free fail
  have dist : elmDistance (padicValNat 2 n) (2*bayWidth d)=padicValNat 2 n-2*bayWidth d := by
    unfold elmDistance;omega
  rw [dist] at H odd scale
  rcases H with ⟨_,low⟩|⟨_,f,x,_,U⟩
  · have gp := ((gardenia_data D free).resolve_left fail.not_ge).2.2.2.2.1
    have grade : padicValNat 2 n+4-4*bayHeight d+4*bayHeight d=padicValNat 2 n+4 := by omega
    have room := (spirea_lower keep low rfl grade).2.2
    exact ⟨m,q,low,legal,eight,Nat.odd_iff.mpr odd,gp,grade,scale,upper,room⟩
  have := U.split
  have := U.lt
  omega

theorem sweetpea_margin (H : Sweetpea e d j h u g m q) (large : 3≤u) :
    q%8=1 ∧ q+2<2^m := by
  have eq := fern_eight H.eight H.lower.first large
  have div : 8∣2^m := pow_dvd_pow _ (by have := H.scale;have := H.gap;omega : 3≤m)
  exact ⟨eq,by have := H.upper;omega⟩

#print axioms sweetpea_data
#print axioms sweetpea_margin

end FiveSeedForest
