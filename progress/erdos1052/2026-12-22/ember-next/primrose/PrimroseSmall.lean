import PrimroseSteps

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {ξ δ : ℤ} {J : ℕ}

theorem primrose_small (bad : PoppyBad e d) (H : Osmanthus D G T l)
    (state : Primrose D d J ξ i z) (small : T≤7) : J < i+49*l := by
  obtain ⟨p,pp,pt⟩ := Nat.exists_prime_and_dvd H.large.ne'
  have pd : p∣D := by rw [H.shape];exact dvd_mul_of_dvd_right pt _
  have le := Nat.le_of_dvd (by have := H.large;omega : 0<T) pt
  have oddp := tarragon_odd H.odd pp pd
  have sm := ulmus_small (p:=p) bad (by have := (quill_facts bad).2.2.1;omega)
  have pos := state.pos
  have cap := state.bound
  have unit : ¬p∣D-z := by
    intro no
    have dv := Nat.dvd_sub pd no
    rw [Nat.sub_sub_self cap.le] at dv
    exact pp.not_dvd_one (by rw [←state.cop.gcd_eq_one];exact Nat.dvd_gcd pd dv)
  have md : D*((d-1)/2^i+1) ≡ D*0+(D-z) [MOD 2^(J-i)] := by
    have hit := state.bits.add_right (D-z)
    rw [add_assoc,Nat.add_sub_of_le cap.le,zero_add] at hit
    rwa [mul_zero,zero_add,mul_add,mul_one]
  obtain ⟨F,base,nof,fp⟩ := H.quotient p pp pt
  by_contra! low
  have size : l*T*p≤J-i := by
    have bd := Nat.mul_le_mul small (le.trans small)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ bd).trans (by omega)
  obtain ⟨j,_,hit⟩ := saffron_collision pp oddp H.odd base pd nof unit
    (by omega) fp (by omega) size md
  exact saffron_tail bad pp oddp sm i j hit

#print axioms primrose_small

end FiveSeedForest
