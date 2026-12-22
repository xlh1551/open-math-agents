import DelphiniumCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem delphinium_two (H : Waterlily d j h m q) (vp : 4≤v) (vw : 2*v<m-2)
    (val : q=2^(m-2)+(1+2^v)) : False := by
  let w := m-2
  let V := 2^v
  let T := 2^(w-2*v)
  let r := 4+2*(w-v)
  have rp : 2^r=16*V^2*T^2 := by
    unfold r V T w
    rw [show 16=2^4 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add]
    congr 1
    omega
  have wv : 2^(m-2)=V^2*T := by unfold V T w;rw [←pow_mul,←pow_add];congr 1;omega
  have vm : 16≤V := Nat.pow_le_pow_right (by decide : 0<2) vp
  have tm : 1≤T := Nat.one_le_pow _ _ (by decide)
  obtain ⟨N,id,lo,hi⟩ := delphinium_compare vm tm val wv rp rfl
  have cut := H.read r N (by unfold r w;omega) lo hi
  have dv : 8∣2^r := pow_dvd_pow 2 (show 3≤r by unfold r;omega)
  have dl := dvd_mul_of_dvd_right dv (2^h)
  have vt := dvd_mul_of_dvd_left (dvd_mul_right 8 T) (V+1)
  apply iris_forbidden H.legal (j-h-r)
  omega

#print axioms delphinium_two

end FiveSeedForest
