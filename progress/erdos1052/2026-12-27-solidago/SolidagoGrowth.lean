import SolidagoRecurrence

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sld_seq_bound {J W L : ℤ} (i : ℕ) (jw : J.natAbs≤D^3)
    (ww : W.natAbs≤D^3) (lw : L.natAbs≤6*D^3) :
    (sldSeq J W L i).natAbs≤2*(8*D^3)^i := by
  induction i using sld_induct with
  | zero => rw [sldSeq,pow_zero,mul_one];exact le_rfl
  | one => rw [sldSeq,pow_one];omega
  | step n ih0 ih1 =>
    rw [sld_seq_step]
    apply (Int.natAbs_add_le _ _).trans
    simp only [Int.natAbs_mul]
    apply (Nat.add_le_add (Nat.mul_le_mul ww ih1)
      (Nat.mul_le_mul (Nat.mul_le_mul jw lw) ih0)).trans
    calc
      _ = 28*(D^3)^2*(8*D^3)^n := by ring
      _ ≤ 128*(D^3)^2*(8*D^3)^n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = _ := by ring

theorem sld_growth {J W L : ℤ} (m : ℕ) (dp : 0<D) (td : T≤D)
    (jw : J.natAbs≤D^3) (ww : W.natAbs≤D^3) (lw : L.natAbs≤6*D^3) :
    (sldForm m T J W L).natAbs≤4*D^2*(8*D^3)^m := by
  have jt : J.natAbs≤8*D^3 := by omega
  have lt : L.natAbs≤8*D^3 := by omega
  have tm : T≤D^2 := td.trans (Nat.le_self_pow (by decide) _)
  have js : J.natAbs^m≤D^2*(8*D^3)^m :=
    (Nat.pow_le_pow_left jt m).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold sldForm
  apply (Int.natAbs_add_le _ _).trans
  apply (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_neg]
  apply (Nat.add_le_add (Nat.add_le_add js
    (Nat.mul_le_mul tm (sld_seq_bound m jw ww lw)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left td 2) (Nat.pow_le_pow_left lt m))).trans
  exact le_of_eq (by ring)

theorem sld_power (base : 7≤A) (ml : 3≤m) :
    4*(2^A)^2*(8*(2^A)^3)^m<2^(5*m*A) := by
  have ex : 2+A*2+(3+A*3)*m<5*m*A := by
    nlinarith only [base,ml,Nat.mul_le_mul_right m base,Nat.mul_le_mul_left A ml]
  rw [show (4:ℕ)=2^2 by decide,show (8:ℕ)=2^3 by decide,
    ←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_mul,←pow_add]
  exact Nat.pow_lt_pow_right (by decide) ex

#print axioms sld_seq_bound
#print axioms sld_growth
#print axioms sld_power

end FiveSeedForest
