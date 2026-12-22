import PoppyRecord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem poppy_compare (H : PoppyRecord e d b s m z h u q x)
    (J : PoppyRecord f g b s m z l v q y) (le : h≤l) : h=l ∧ x=y ∧ u=v ∧ e=f := by
  let r := l-h
  have := H.scale
  have := J.scale
  have := H.gap
  have := J.ht
  have := poppy_close H J
  have bound : 8*r≤e+2*s := by unfold r;omega
  have shift : (f+v)/2=r*2+(e+u)/2 := by unfold r;omega
  have next : y^2+4*2^v=(2^r)^2*(4*q*2^((e+u)/2))+q^2 := by
    rw [J.eq,shift,pow_add,←pow_mul]
    ring
  have kp : 1≤2^r := by exact (by positivity : 0<2^r)
  obtain ⟨same,odd⟩ := poppy_shift H.eq next kp J.ox (poppy_small H) (poppy_small J)
    (Nat.pow_le_pow_left H.cap 2) (H.big r bound)
  have rz : r=0 := by
    by_contra! n
    have dv : 2∣2^r := pow_dvd_pow 2 (show 1≤r by omega)
    omega
  rw [rz,pow_zero,one_mul] at same
  rw [rz,pow_zero,one_pow,one_mul,←same] at next
  have := H.eq
  have eq : u=v := Nat.pow_right_injective (by decide : 1<(2:ℕ)) (show 2^u=2^v by omega)
  unfold r at rz
  omega

#print axioms poppy_compare

end FiveSeedForest
