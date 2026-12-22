import IndigoTrial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem indigo_cycle (large : 3≤a) : 2^a%120=2^(a%4+4)%120 := by
  have left := nerine_cycle a
  have right := nerine_cycle (a%4+4)
  rw [show (a%4+4)%4=a%4 by omega] at right
  have ea : 8∣2^a := pow_dvd_pow 2 large
  have eb : 8∣2^(a%4+4) := pow_dvd_pow 2 (by omega : 3≤a%4+4)
  omega

theorem indigo_crt (H : GingerRecord e d j h u g m q k) (res : e%6=1) (five : e%5≠0)
    (large : 3≤a) (cp : 1≤c) (small : c≤15) (form : 2^a+c=e)
    (range : u=a+r) (lo : 3≤r) (eq : k+t=2^r) (bound : t≤C) (ma : a≤m)
    (ok : IndigoCRT (c*t) C) : IndigoCases c t ((2*(m-a))%8) := by
  have ep := indigo_cycle large
  have rp := indigo_cycle lo
  rw [show r%4=(u%8+4-a%4)%4 by omega] at rp
  have ev : (2^(a%4+4)+c)%120=e%120 := by omega
  have sp := H.witness.lower.split
  have par := hyssop_even H
  have four : 4∣2^r := pow_dvd_pow 2 (by omega : 2≤r)
  have div : c*t/c=t := Nat.mul_div_cancel_left _ cp
  have hit := ok ⟨c,by omega⟩ cp (Nat.mul_mod_right _ _)
  simp only [div] at hit
  have h1 := hit (by omega) bound ⟨a%4,by omega⟩
  simp only [ev] at h1
  have h2 := h1 (by omega) (by omega) ⟨u%8,by omega⟩ (by dsimp;omega)
  have key := H.witness.exactK.trans (xenon_reduce e u).symm
  have sc := H.scale
  have gd := H.grade
  have ho := H.odd
  have out := h2 (by dsimp;omega)
  rw [show 2*(m-a)%8=(u%8+e%120+8-2*(a%4))%8 by omega]
  exact out

#print axioms indigo_cycle
#print axioms indigo_crt

end FiveSeedForest
