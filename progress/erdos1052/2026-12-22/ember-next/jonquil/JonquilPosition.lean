import JonquilRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jon_position (H : LantanaBand d j a D u q)
    (time : 2*t=u+1) (lt : v<t) (big : 5≤v) (phase : v%4=1) (even : t%2=0)
    (room : u≤a) (sq : q=2^u+(2^v-1)^2) : False := by
  let k := t-v
  have ks : t=v+k := by unfold k;omega
  have link : 2^(2*k+1)*2^(2*v)=4*2^u := by
    rw [←pow_add,show (4:ℕ)=2^2 by decide,←pow_add]
    congr 1
    omega
  have below := H.below
  have above := H.above
  rw [sq] at below above
  obtain ⟨low,high⟩ := jon_close big
  obtain ⟨l,r⟩ := jon_ratio H.low H.high link low high below above
  rw [Nat.mul_sub] at l r
  have pos := lantana_parent H.legal H.pos H.sum H.room (by omega : 1≤2*k+1)
    (by omega) (by omega) (by omega)
  omega

theorem jon_minus (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (lt : v<t) (big : 2≤v) (sq : q=2^(2*bayWidth d-e)+(2^v-1)^2) : False := by
  obtain ⟨scale,even⟩ := jon_scale bad upper H lt sq
  have band := (fox_band bad upper H).1
  rw [scale,Nat.add_sub_cancel] at band
  have st := H.scale
  have room := H.wide
  have time := H.time
  have hu := H.hu
  have shape : q=2^(bayWidth d-x)+(2^v-1)^2 := by rw [←hu];exact sq
  have phase := lantana_upper H.high H.legal shape big (by omega) (by omega)
  exact jon_position band time lt (by omega) (by omega) even (by omega) sq

#print axioms jon_position
#print axioms jon_minus

end FiveSeedForest
