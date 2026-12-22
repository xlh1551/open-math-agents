import ThistlePrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thistle_three (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) : q%3=0 := by
  have dm : d ≡ 1 [MOD 3] := by
    unfold Nat.ModEq
    have := nerine_fifteen H.legal
    have := H.lower.big
    omega
  have sq := (tamarisk_fifteen H T).of_dvd (by decide : 3∣15)
  have step := ((show 2^u ≡ 2 [MOD 3] from sweetpea_two H.odd).mul sq).add_right 1
  rw [H.lower.first] at step
  have hit := (dm.symm.mul_right q).trans step
  rw [one_mul] at hit
  exact hit

theorem thistle_inverse (large : 1<A) (size : A≤2^p) (room : 2*p<m)
    (cube : m≤3*l) (dv : 2^l∣A-1) :
    ∃ b, b<2^m ∧ A*b=(A-1)^3+1 ∧ A*b ≡ 1 [MOD 2^m] := by
  let b := (A-2)*(A-1)+1
  have eq : A*b=(A-1)^3+1 := by
    unfold b
    have a : A-1=A-2+1 := by omega
    have c : A=A-2+2 := by omega
    rw [a]
    conv_lhs => lhs;rw [c]
    ring
  have bd : b<2^m := by
    have sm : b≤A^2 := by
      unfold b
      have a : A-1=A-2+1 := by omega
      have c : A=A-2+2 := by omega
      rw [a]
      conv_rhs => lhs;rw [c]
      nlinarith
    apply sm.trans_lt
    apply (Nat.pow_le_pow_left size 2).trans_lt
    rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨b,bd,eq,?_⟩
  rw [eq]
  apply Nat.add_modEq_right_iff.mpr
  have mul := pow_dvd_pow_of_dvd dv 3
  rw [←pow_mul] at mul
  exact (pow_dvd_pow 2 (by omega : m≤l*3)).trans mul

#print axioms thistle_three
#print axioms thistle_inverse

end FiveSeedForest
