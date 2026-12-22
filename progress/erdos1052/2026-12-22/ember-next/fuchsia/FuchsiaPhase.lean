import FuchsiaRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fuchsia_phase (H : Sweetpea e d j h u g m q)
    (oh : h%4=1) (iy : Ivy Y) (val : q=2^w+z) (mw : m=w+2)
    (sum : Y+z+2*2^w=2*2^h*2^w) : z ≡ 2*2^w [MOD 15] ∧ w%2=0 := by
  have yp := nerine_fifteen iy
  have hm : 2^h ≡ 2 [MOD 15] := by rw [Nat.ModEq,nerine_cycle,oh];rfl
  have aux := (hm.mul_left 2).mul_right (2^w)
  rw [←sum,Nat.ModEq] at aux
  have zm : z ≡ 2*2^w [MOD 15] := by rw [Nat.ModEq];omega
  have q3 : q%3=0 := by rw [Nat.ModEq] at zm;omega
  obtain ⟨mr,_,_,qr⟩ := glad_phase H (by omega)
  have ou := Nat.odd_iff.mp H.odd
  rw [Nat.ModEq,Nat.add_mod,Nat.mul_mod,nerine_cycle u] at qr
  refine ⟨zm,?_⟩
  by_contra! no
  have je : j%4=0 ∨ j%4=2 := by omega
  have ue : u%4=1 ∨ u%4=3 := by omega
  rcases je with hj|hj <;> rcases ue with hu|hu <;> rw [hj,hu] at qr <;> norm_num at qr <;> omega

#print axioms fuchsia_phase

end FiveSeedForest
