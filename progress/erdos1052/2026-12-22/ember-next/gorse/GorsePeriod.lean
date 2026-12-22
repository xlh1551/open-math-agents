import FreesiaResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem gorse_four (eight : d%8=1) (hit : 2^w∣Q*d+A) (low : 2≤w) :
    4∣Q+A := by
  have md : d ≡ 1 [MOD 4] := by unfold Nat.ModEq;omega
  have dv : 4∣Q*d+A := (pow_dvd_pow 2 low).trans hit
  have aux := (md.mul_left Q).add_right A
  rw [mul_one] at aux
  exact Nat.modEq_zero_iff_dvd.mp (aux.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv))

theorem gorse_period (legal : Ivy (d-1)) (eight : d%8=1) (odd : A%2=1)
    (gt : 2*A≤Q) (hit : 2^w∣Q*d+A) (pos : 0<r) (small : r+2≤w) :
    ¬Q∣2^r*A-A := by
  intro dv
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' pos
  obtain ⟨F,eq⟩ := dv
  have four := gorse_four eight hit (by omega)
  have oq : Odd Q := Nat.odd_iff.mpr (by omega)
  have nz : 0<2^m := by positivity
  have lower := Nat.le_mul_of_pos_left A nz
  have link : Q*F+A=2^(m+1)*A := by rw [pow_succ,mul_right_comm] at eq ⊢;omega
  have fp : 0<F := by
    by_contra! no
    rw [show F=0 by omega,mul_zero,pow_succ,mul_right_comm] at link
    omega
  have low : F≤2^m := by
    apply le_of_mul_le_mul_right _ (by omega : 0<A)
    have := Nat.mul_le_mul_right F gt
    rw [pow_succ,mul_right_comm] at link
    rw [mul_assoc,mul_comm A F] at this
    omega
  have a : 2^(m+3)∣Q*d+A := (pow_dvd_pow 2 (by omega : m+3≤w)).trans hit
  have b : 2^(m+3)∣Q*(F+2*2^m)+A := by
    rw [show Q*(F+2*2^m)+A=2^(m+1)*(Q+A) by rw [pow_succ] at link ⊢;nlinarith,
      show m+3=m+1+2 by omega,pow_add 2 (m+1)]
    exact Nat.mul_dvd_mul_left _ four
  have co := (Nat.coprime_two_right.mpr oq).pow_right (m+3)
  have md := (Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
  have step := Nat.ModEq.cancel_left_of_coprime co.symm (Nat.ModEq.add_right_cancel' A md)
  exact low.not_gt (iris_block legal (by omega) fp step)

#print axioms gorse_four
#print axioms gorse_period

end FiveSeedForest
