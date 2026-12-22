import FoxgloveOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S W : ℕ}

theorem fox_short_mod (ws : W^2 ≡ 1+2*R [MOD 4*R]) (sd : 4*R∣S)
    (hit : 4*V+(1+3*W^2) ≡ S [MOD 2*S]) :
    4*(V+1) ≡ 2*R [MOD 4*R] := by
  have zero := (hit.of_dvd (sd.trans (dvd_mul_left S 2))).trans (Nat.modEq_zero_iff_dvd.mpr sd)
  have aux := (((ws.symm.mul_left 3).add_left 1).add_left (4*V)).trans zero
  apply Nat.ModEq.add_right_cancel' (6*R)
  rw [show 4*(V+1)+6*R=4*V+(1+3*(1+2*R)) by ring]
  exact aux.trans (Nat.modEq_zero_iff_dvd.mpr (show 4*R∣2*R+6*R from ⟨2,by ring⟩)).symm

theorem fox_short (H : FoxShape u x y b S W B)
    (legal : Ivy V) (yo : Y%2=1) (adj : Y+W=X ∨ X+W=Y) (div : b∣X)
    (hit : 4*V+(1+3*W^2) ≡ S [MOD 2*S]) (eq : Y+1=2^r*(2*z+1))
    (rr : r%4=0) (short : r+2≤y) : False := by
  have rp : 2≤r := by
    by_contra! no
    rw [show r=0 by omega,pow_zero,one_mul] at eq
    omega
  have dom := H.dom
  rw [H.side,H.base,←pow_succ'] at dom
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp dom
  have xd : 2*2^r∣X := by
    apply dvd_trans _ div
    rw [H.base,←pow_succ']
    exact pow_dvd_pow _ (by omega)
  have sd : 4*2^r∣S := by
    rw [H.side,show (4:ℕ)=2^2 by decide,←pow_add];exact pow_dvd_pow _ (by omega)
  have sqm := (fox_swap yo (Nat.odd_iff.mp H.ow) xd adj).trans (fox_square (pow_dvd_pow 2 rp) eq)
  have aux := fox_short_mod sqm sd hit
  have stop := fox_order legal (by omega : 2≤r+1) (by rw [pow_succ',show 2*(2*2^r)=4*2^r by ring];exact aux)
  omega

#print axioms fox_short_mod
#print axioms fox_short

end FiveSeedForest
