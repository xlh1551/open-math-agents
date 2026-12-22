import CalendulaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem calendula_scaled (bad : PoppyBad e d) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e])
    (large : 2*bayWidth d+29 ≤ e) (edge : e ≤ 2*bayWidth d+Nat.log 2 e) :
    let Y := (2:ℤ)^((e-2*bayWidth d)/2)
    16384*R < -993*Y ∨ 2195*Y < 16384*R := by
  intro Y
  by_contra! inside
  obtain ⟨m,q,H⟩ := sweetpea_data bad (by omega)
  let u := e-2*bayWidth d
  let v := u/2
  have time : u=2*v+1 := by
    have := Nat.odd_iff.mp H.odd
    unfold v u
    omega
  have near : u ≤ Nat.log 2 e := by unfold u;omega
  obtain ⟨_,oe,oq,small,hit⟩ := bell_signed bad H time near res
  have low : 16384 ≤ 2^v :=
    Nat.pow_le_pow_right (by decide : 0<2) (show 14≤v by unfold v u;omega)
  have cast : ((2^v:ℕ):ℤ)=Y := by unfold Y v u;norm_cast
  obtain ⟨lo,hi⟩ := calendula_sign (R:=R) low (by rw [cast];exact inside.1)
    (by rw [cast];exact inside.2)
  have pow : 2^u=2*(2^v)^2 := by rw [time,pow_succ',mul_comm 2 v,pow_mul]
  rw [←pow,cast] at lo hi
  have ep := (Nat.pow_le_pow_right (by decide : 0<2) near).trans
    (Nat.pow_log_le_self 2 (by omega : e≠0))
  change q ≡ 1+2*(Y-R).natAbs^2 [MOD e] at hit
  have eq := bell_equal oe oq small hit (by omega)
  rw [←eq] at lo hi
  exact bell_middle bad H lo hi _ eq

#print axioms calendula_scaled

end FiveSeedForest
