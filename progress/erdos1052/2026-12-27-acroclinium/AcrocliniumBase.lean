import AbutilonComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def acrL (m t D C H a b : ℕ) : ℤ :=
  (m:ℤ)*((C:ℤ)*D^2-H*D)+((m:ℤ)-t)*((a:ℤ)-b)

theorem acr_t (tt : t=2*k+1) (dd : D=2^k) : t≤D^2 := by
  subst t D
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 2 k,mul_pow]
    omega

theorem acr_scale (A J W L : ℤ) (m D : ℕ) :
    sldForm m D (A*J) (A*W) (A*L)=A^m*sldForm m D J W L := by
  unfold sldForm
  rw [zph_seq_scale,←mul_neg,mul_pow,mul_pow]
  ring

theorem acr_div {J W L : ℤ} (j : (2:ℤ)^c∣J) (w : (2:ℤ)^c∣W)
    (l : (2:ℤ)^c∣L) (m D : ℕ) : (2^c)^m ∣ (sldForm m D J W L).natAbs := by
  obtain ⟨J',rfl⟩ := j
  obtain ⟨W',rfl⟩ := w
  obtain ⟨L',rfl⟩ := l
  rw [acr_scale,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  exact dvd_mul_right _ _

theorem acr_growth {J W L : ℤ} (m D : ℕ) (jb : J.natAbs≤R)
    (wb : W.natAbs≤R) (lb : L.natAbs≤R) :
    (sldForm m D J W L).natAbs≤(1+2*D*2^m+D^2)*R^m := by
  unfold sldForm
  apply (Int.natAbs_add_le _ _).trans
  apply (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast]
  apply (Nat.add_le_add
    (Nat.add_le_add (Nat.pow_le_pow_left jb m)
      (Nat.mul_le_mul_left D (zph_seq_bound m jb wb lb)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lb m))).trans
  exact le_of_eq (by rw [mul_pow (2:ℕ) R m];ring)

#print axioms acr_t
#print axioms acr_scale
#print axioms acr_div
#print axioms acr_growth

end FiveSeedForest
