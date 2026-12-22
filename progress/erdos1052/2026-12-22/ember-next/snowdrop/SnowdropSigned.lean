import SnowdropBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem snowdrop_signed (bad : PoppyBad e d) (ep : e.Prime) {c : ℤ}
    (odd : A%2=1) (ap : A≤2^L) (cp : c.natAbs≤2^L)
    (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)]) :
    let s := Nat.log 2 e
    let b := e-2*bayWidth d-s
    18*Nat.log 2 s≤589+5*(b+L) := by
  intro s b
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,q,k,H⟩ := ginger_data D free ep fail
  have dist := H.dist
  have bp : 3≤b := by unfold b s;omega
  have cap := xenon_limit (a:=b) H.witness ep.pos (by unfold b;omega)
  obtain ⟨rp,pr,kr,qr⟩ := ranunculus_radius ap cp bp cap
  have bad : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,fail⟩
  have bound := snowdrop_rate bad H odd res rp pr kr qr
  have le := ranunculus_log (b+L)
  change 18*Nat.log 2 s≤574+5*(Nat.log 2 (6*2^(b+L))+1) at bound
  omega

#print axioms snowdrop_signed

end FiveSeedForest
