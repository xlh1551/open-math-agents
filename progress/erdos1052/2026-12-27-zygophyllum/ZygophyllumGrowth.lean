import ZygophyllumNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zph_seq_bound {J W L : ℤ} (i : ℕ) (jb : J.natAbs≤D)
    (wb : W.natAbs≤D) (lb : L.natAbs≤D) :
    (sldSeq J W L i).natAbs≤2*(2*D)^i := by
  induction i using sld_induct with
  | zero =>
    rw [sldSeq,pow_zero,mul_one]
    exact le_rfl
  | one =>
    rw [sldSeq,pow_one]
    omega
  | step n ih0 ih1 =>
    rw [sld_seq_step]
    apply (Int.natAbs_add_le _ _).trans
    simp only [Int.natAbs_mul]
    apply (Nat.add_le_add (Nat.mul_le_mul wb ih1)
      (Nat.mul_le_mul (Nat.mul_le_mul jb lb) ih0)).trans
    calc
      _ = 6*D^2*(2*D)^n := by
        rw [pow_succ (2*D) n]
        ring
      _ ≤ 8*D^2*(2*D)^n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = _ := by
        rw [pow_add (2*D) n 2]
        ring

theorem zph_growth {J W L : ℤ} (m : ℕ) (jb : J.natAbs≤D)
    (wb : W.natAbs≤D) (lb : L.natAbs≤D) :
    (zphY m J W L).natAbs≤(5+4*2^m)*D^m := by
  unfold zphY
  apply (Int.natAbs_add_le _ _).trans
  apply (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg]
  change 4*J.natAbs^m+2*(sldSeq J W L m).natAbs+L.natAbs^m≤_
  apply (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left jb m))
      (Nat.mul_le_mul_left 2 (zph_seq_bound m jb wb lb)))
    (Nat.pow_le_pow_left lb m)).trans
  exact le_of_eq (by rw [mul_pow (2:ℕ) D m];ring)

theorem zph_coeff (ml : 3≤m) (zp : 1≤Z) (cx : C≤X) (hx : H≤X)
    (mag : max a b≤Z*H) :
    4*m*C≤4*m*Z*X ∧ 4*m*H≤4*m*Z*X ∧ (zphL m C H a b).natAbs≤4*m*Z*X := by
  have zx : X≤Z*X := Nat.le_mul_of_pos_left X (by omega)
  have cz := cx.trans zx
  have hz := hx.trans zx
  have mz : max a b≤Z*X := mag.trans (Nat.mul_le_mul_left Z hx)
  have az := (le_max_left a b).trans mz
  have bz := (le_max_right a b).trans mz
  rw [mul_assoc (4*m) Z X]
  refine ⟨Nat.mul_le_mul_left (4*m) cz,Nat.mul_le_mul_left (4*m) hz,?_⟩
  have bound (K v : ℕ) (kb : K≤2*m*(Z*X)) (vz : v≤Z*X) : K+(m+1)*v≤4*m*(Z*X) := by
    calc
      _ ≤ 2*m*(Z*X)+2*m*(Z*X) := Nat.add_le_add kb (Nat.mul_le_mul (by omega) vz)
      _ = _ := by ring
  have left := bound (m*C) a (Nat.mul_le_mul (show m≤2*m by omega) cz) az
  have right := bound (2*m*H) b (Nat.mul_le_mul_left (2*m) hz) bz
  unfold zphL
  omega

#print axioms zph_seq_bound
#print axioms zph_growth
#print axioms zph_coeff

end FiveSeedForest
