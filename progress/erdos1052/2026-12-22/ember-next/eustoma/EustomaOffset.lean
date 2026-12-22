import EustomaEven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem eust_three (H : EustData e d f x j h u t m q) (ev : j%2=0) :
    q ≡ 2^u [MOD 3] := by
  have dp := H.high.big
  have lt := H.high.below
  have dm : d%3=1 := by have := nerine_fifteen H.legal;omega
  have dd : (2^j-d)%3=0 := by have := bell_even ev;omega
  have main := H.high.first
  rw [←H.hu] at main
  have step := congrArg (· % 3) main
  rw [Nat.add_mod,Nat.pow_mod (2^j-d),dd,Nat.mul_mod d,dm,one_mul,Nat.mod_mod] at step
  unfold Nat.ModEq
  simpa using step.symm

theorem eust_offset (oe : e%6=1) (ot : Odd T)
    (eight : q ≡ 1+B [MOD 8]) (three : q ≡ B [MOD 3])
    (eq : B+T^2=q+e*c) (cp : 0<c) :
    8∣c ∧ (c%3=0 ∨ c%3=1) ∧ 16≤c := by
  have hit : e*c ≡ 0 [MOD 8] := by
    apply Nat.ModEq.add_left_cancel' q
    rw [←eq,add_zero,add_comm B]
    exact ((show T^2 ≡ 1 [MOD 8] from nerine_eight ot).add_right B).trans eight.symm
  have cop : Nat.Coprime 8 e := by
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (show e%2=1 by omega))).symm.pow_left 3
  have dvd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime cop
    (show e*c ≡ e*0 [MOD 8] by rwa [mul_zero]))
  have ct : T^2 ≡ c [MOD 3] := by
    apply Nat.ModEq.add_left_cancel' B
    rw [eq]
    simpa only [one_mul] using three.add ((show e ≡ 1 [MOD 3] by unfold Nat.ModEq;omega).mul_right c)
  have vals : T^2%3=0 ∨ T^2%3=1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt T (by decide : 0<3)
    interval_cases T%3 <;> decide
  unfold Nat.ModEq at ct
  exact ⟨dvd,by omega,by omega⟩

#print axioms eust_three
#print axioms eust_offset

end FiveSeedForest
