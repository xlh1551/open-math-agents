import AbutilonNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem abt_seq_bits {J W L : ℤ} (dw : (2:ℤ)∣W) (dl : (2:ℤ)∣L) (i : ℕ) :
    (2:ℤ)^((i+1)/2)∣sldSeq J W L i := by
  induction i using sld_induct with
  | zero => exact one_dvd _
  | one => exact dw
  | step i ih ih' =>
    rw [sld_seq_step]
    have left := mul_dvd_mul dw ih'
    have right := mul_dvd_mul (dvd_mul_of_dvd_right dl J) ih
    rw [←pow_succ'] at left right
    exact dvd_add ((pow_dvd_pow _ (by omega)).trans left)
      ((pow_dvd_pow _ (by omega)).trans right)

theorem abt_zero_even {J W L : ℤ} (de : (2:ℤ)∣(D:ℤ)) (zero : abtY m D J W L=0) :
    (2:ℤ)∣L := by
  have fac : (-L)^m=(D:ℤ)*(sldSeq J W L m-D*J^m) := by
    unfold abtY at zero
    linear_combination zero
  have dl := zph_even_power (m:=m) (x:=-L) (by rw [fac];exact dvd_mul_of_dvd_left de _)
  omega

theorem abt_common {J W L : ℤ} (kp : 1≤k) (dd : D=2^k) (ml : 2*k<m)
    (zero : abtY m D J W L=0) : (2:ℤ)∣J ∧ (2:ℤ)∣W ∧ (2:ℤ)∣L := by
  have hD : (D:ℤ)=2^k := by simp [dd]
  have dp : (D:ℤ)≠0 := by rw [hD];positivity
  have de : (2:ℤ)∣(D:ℤ) := by rw [hD];exact pow_dvd_pow _ kp
  have dl := abt_zero_even de zero
  have dn : (2:ℤ)∣-L := by omega
  have div : (D:ℤ)^2*2∣(-L)^m := by
    rw [hD,←pow_mul,←pow_succ]
    exact (pow_dvd_pow _ (by omega : k*2+1≤m)).trans (pow_dvd_pow_of_dvd dn m)
  obtain ⟨a,ha⟩ := div
  have rel : (D:ℤ)*(J^m+2*a)=sldSeq J W L m := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ dp
    unfold abtY at zero
    rw [ha] at zero
    rw [mul_zero]
    linear_combination zero
  have ds : (2:ℤ)∣sldSeq J W L m := by rw [←rel];exact dvd_mul_of_dvd_left de _
  have dw := zph_even_seq (by omega) dl ds
  have full : (D:ℤ)*2∣sldSeq J W L m := by
    rw [hD,←pow_succ]
    exact (pow_dvd_pow _ (by omega : k+1≤(m+1)/2)).trans (abt_seq_bits dw dl m)
  obtain ⟨b,hb⟩ := full
  rw [hb,mul_assoc] at rel
  have eq := mul_left_cancel₀ dp rel
  exact ⟨zph_even_power (m:=m) (by omega),dw,dl⟩

theorem abt_descend (kp : 1≤k) (dd : D=2^k) (ml : 2*k<m) (n : ℕ) :
    ∀ J W L : ℤ, J.natAbs=n → J≠0 → abtY m D J W L≠0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J W L size jn eq
    obtain ⟨⟨j,rfl⟩,⟨w,rfl⟩,⟨l,rfl⟩⟩ := abt_common kp dd ml eq
    rw [Int.natAbs_mul] at size
    change 2*j.natAbs=n at size
    have jp : j≠0 := by omega
    have pos := Int.natAbs_pos.mpr jp
    rw [abt_scale] at eq
    exact ih j.natAbs (by omega) j w l rfl jp
      ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (by decide)))

theorem abt_zero_lift {J W L : ℤ} (de : (2:ℤ)∣(D:ℤ)) (i : ℕ)
    (hj : (2:ℤ)^i∣J) (hw : (2:ℤ)^i∣W) (eq : abtY m D J W L=0) : (2:ℤ)^i∣L := by
  induction i generalizing J W L with
  | zero => exact one_dvd _
  | succ i ih =>
    have cut (x y : ℤ) (h : 2*x∣2*y) : x∣y := by
      obtain ⟨z,hz⟩ := h
      rw [mul_assoc] at hz
      exact ⟨z,mul_left_cancel₀ (by decide : (2:ℤ)≠0) hz⟩
    have dv : (2:ℤ)∣2^(i+1) := pow_dvd_pow _ (show 1 ≤ i+1 by omega)
    obtain ⟨j,rfl⟩ := dv.trans hj
    obtain ⟨w,rfl⟩ := dv.trans hw
    obtain ⟨l,rfl⟩ := abt_zero_even de eq
    rw [abt_scale] at eq
    rw [pow_succ'] at hj hw ⊢
    exact mul_dvd_mul_left 2 (ih (cut _ _ hj) (cut _ _ hw)
      ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (by decide))))

#print axioms abt_seq_bits
#print axioms abt_zero_even
#print axioms abt_common
#print axioms abt_descend
#print axioms abt_zero_lift

end FiveSeedForest
