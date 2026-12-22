import NarcissusHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem narcissus_phase (big : 24≤u) (eq : u ≡ 2*r [MOD 16]) :
    kerriaE (narcissusX u)%16=(9+2*r*(2*r+1))%16 := by
  have z := (narcissus_center big).2.1
  have md : 4*narcissusA u+1 ≡ 9 [MOD 16] := by unfold Nat.ModEq;omega
  rw [narcissus_id,add_right_comm]
  exact md.add (eq.mul (eq.add_right 1))

theorem narcissus_factors (large : 3≤N) (size : 8*N≤u) (div : primorial N∣u)
    (pp : p.Prime) (hit : p∣kerriaE (narcissusX u)) : N<p ∧ p%6=1 := by
  have le := narcissus_size (by omega : 24≤u)
  have dv : primorial N∣narcissusX u := dvd_add
    (dvd_mul_of_dvd_right (primorial_dvd_primorial (by omega : N≤narcissusY u)) 4) div
  have high : N<p := by
    by_contra! low
    have pd := (pp.dvd_primorial_iff.mpr low).trans dv
    have ds := dvd_add (dvd_pow pd (by decide : 2≠0)) pd
    have one : p∣1 := (Nat.dvd_add_right ds).mp hit
    exact pp.ne_one (Nat.dvd_one.mp one)
  exact ⟨high,kerria_residue (by omega) pp hit⟩

#print axioms narcissus_phase
#print axioms narcissus_factors

end FiveSeedForest
