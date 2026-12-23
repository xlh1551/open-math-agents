import IlexSwitch

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ileNode (i c v : ℕ) : Bool :=
  decide (2^i≤c+v+1) && decide (c+v≤2^i) &&
  endiveDigit (c%15) && endiveDigit (v%15) &&
  ((v+1)%11 != 0) && ((v+1)%13 != 0) &&
  ((c+1)%11 != 0) && ((c+1)%13 != 0) &&
  ((c+1)%29 != 0) && ((c+1)%37 != 0)

def ileWalk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,c,v => !ileNode i c v || decide (v≤1)
  | s+1,i,c,v => !ileNode i c v || [0,1].all fun x => [0,1].all fun y =>
      ileWalk s (i+1) (2*c+x) (2*v+y)

set_option maxHeartbeats 30000000

theorem ile_walk : ileWalk 527 1 1 0=true := by decide +kernel

theorem ile_upper (H : DorRun e d u g m t f x q a) (deep : i<a)
    (prime : p.Prime) (oddp : p≠2) (small : p≤41) (cyc : 2^1260 ≡ 1 [MOD p]) :
    ¬p∣urtX d a i+1 := by
  obtain ⟨phase,dv,_⟩ := dor_wei_phase H
  have rm := H.room
  have sz := H.size
  have hc := H.main.main.hc
  have hh := wei_reduce cyc phase.symm
  have ha := wei_reduce cyc (Nat.mod_eq_zero_of_dvd dv).symm
  rw [pow_one] at hh
  rw [pow_zero] at ha
  have no := saffron_avoid H.bad prime oddp (small.trans_lt (nym_data H.bad H.main).1)
    (bayWidth d-bayHeight d-(a+i))
  obtain ⟨top,bound⟩ := dor_rdo_top H deep
  have eq := H.main.band.sum
  generalize hx : 2^bayWidth d-d=E at eq
  rw [show bayWidth d=bayHeight d+(a+i)+(bayWidth d-bayHeight d-(a+i)) by omega,
    pow_add] at eq
  have fl := endive_floor H.main.band.pos eq (by positivity)
  unfold jsnTop at top
  rw [hx] at top
  rw [top] at fl
  intro hit
  have aux := hit.modEq_zero_nat.add_left (rdoU d a i)
  rw [show rdoU d a i+(urtX d a i+1)=2^i by unfold urtX;omega,add_zero] at aux
  have aa := ha.mul_right (2^i)
  rw [←pow_add,one_mul] at aa
  have high := hh.mul aa
  rw [←pow_add,two_mul] at high
  have rel : (d-1)/2^(bayWidth d-bayHeight d-(a+i))+1+(2^(a+i)+rdoU d a i)=
      2^(bayHeight d+(a+i)) := by omega
  rw [←rel] at high
  exact no (Nat.add_modEq_right_iff.mp (high.trans (aa.add aux.symm).symm))

#print axioms ile_walk
#print axioms ile_upper

end FiveSeedForest
