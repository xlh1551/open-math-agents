import RanunculusRadius

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ranunculus_signed (bad : PoppyBad e d) (ep : e.Prime) {c : ℤ}
    (odd : A%2=1) (ap : A≤2^L) (cp : c.natAbs≤2^L)
    (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)]) :
    let s := Nat.log 2 e
    let b := e-2*bayWidth d-s
    4*Nat.log 2 s<63+7*(b+L) ∧ 324*Nat.log 2 s≤17773+295*(b+L) := by
  intro s b
  have sp : 0<s := Nat.le_log_of_pow_le (by decide) ep.two_le
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,q,k,H⟩ := ginger_data D free ep fail
  have dist := H.dist
  have bp : 3≤b := by unfold b s;omega
  have cap := xenon_limit (a:=b) H.witness ep.pos (by unfold b;omega)
  obtain ⟨rp,pr,kr,qr⟩ := ranunculus_radius ap cp bp cap
  have bad : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,fail⟩
  refine ⟨ranunculus_poly sp (quercus_polynomial bad H odd res rp pr kr qr),?_⟩
  have bound := quercus_rate bad H odd res rp pr kr qr
  have le := ranunculus_log (b+L)
  change 324*Nat.log 2 s≤16888+295*(Nat.log 2 (6*2^(b+L))+1) at bound
  omega

#print axioms ranunculus_signed

end FiveSeedForest
