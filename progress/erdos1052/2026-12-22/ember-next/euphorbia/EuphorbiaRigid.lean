import EuphorbiaConflict

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem euphorbia_rigid (data : Delphinium D Y w u z)
    (vp : 4≤v) (vr : v%4=0) (vl : v<L) (lr : L%4=1)
    (lw : 2*L<w) (co : s%2=1) (val : z=1+2^v+2^L*s) : False := by
  obtain ⟨a,va,ar,al,lb,alt⟩ := euphorbia_multiple vp vr vl lr
  rcases alt with ⟨H,sum⟩|⟨big,H,sum⟩
  · exact euphorbia_odd data val vp vl lw lr co va ar al lb sum
  obtain ⟨A,ap,atop,hit⟩ := euphorbia_even data val vp vl lw big al lb sum
  let k := a+v-L
  have eq : a+v=L+k := by unfold k;omega
  have cut : D+1+2^L*s ≡ A+2^L*2^k [MOD 2^L*2^(k+1)] := by
    rw [←pow_add,←pow_add,←add_assoc,←eq]
    exact hit
  obtain ⟨x,ix,xv⟩ := euphorbia_cut data.legal (by omega : 1≤L) ap atop cut
  have dv := delphinium_top data val vp vl lw
  have yd := (pow_dvd_pow 2 (show k+1≤w-L by omega)).trans dv
  exact euphorbia_conflict ix data.iy co (by omega) xv yd

#print axioms euphorbia_rigid

end FiveSeedForest
