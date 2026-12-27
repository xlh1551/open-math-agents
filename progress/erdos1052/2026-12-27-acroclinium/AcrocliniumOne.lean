import AcrocliniumDifference

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_seq_mono {J W L R : ℤ} (jp : 0≤J) (wp : 0≤W)
    (lp : 0≤L) (lr : L≤R) (n : ℕ) : sldSeq J W L n≤sldSeq J W R n := by
  induction n using sld_induct with
  | zero => exact le_rfl
  | one => exact le_rfl
  | step i ih ih' =>
    rw [sld_seq_step,sld_seq_step]
    exact add_le_add (mul_le_mul_of_nonneg_left ih' wp)
      (mul_le_mul (mul_le_mul_of_nonneg_left lr jp) ih (sld_seq_nonneg jp wp lp i)
        (mul_nonneg jp (lp.trans lr)))

theorem acr_upper_one {J W L : ℤ} (om : Odd m) (wp : 0≤W) (wj : W≤J)
    (lt : J-W<L) : sldForm m 1 J W L≠0 := by
  have hp : 0≤J-W := by omega
  have seq := acr_seq_mono (wp.trans wj) wp hp lt.le m
  have strict : (J-W)^m<L^m := by
    cases m with
    | zero => have := Nat.odd_iff.mp om;omega
    | succ i =>
      rw [pow_succ',pow_succ']
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp lt.le i) hp)
        (mul_lt_mul_of_pos_right lt (pow_pos (hp.trans_lt lt) i))
  have base := acr_zero_form J W m
  apply ne_of_lt
  unfold sldForm at base ⊢
  rw [om.neg_pow] at base ⊢
  linarith only [base,seq,strict]

theorem acr_one_value (m C H a b : ℕ) :
    acrL m 1 1 C H a b=((m*C:ℕ):ℤ)-((m*H:ℕ):ℤ)+((m:ℤ)-1)*((a:ℤ)-b) := by
  unfold acrL
  push_cast
  ring

theorem acr_one_low (om : Odd m) (ml : 3≤m) (even : 2∣H) (eq8 : q ≡ 1+B [MOD 8])
    (eq : q+2*H*1+2*p*b=1+B+2*1*1^2+2*p*a) :
    sldForm m 1 (m*1:ℕ) (m*H:ℕ) (acrL m 1 1 1 H a b)≠0 := by
  have ne : a≠b := by
    intro same
    rw [same] at eq
    unfold Nat.ModEq at eq8
    omega
  have dm : (2:ℤ)∣(m:ℤ)-1 := by have := Nat.odd_iff.mp om;omega
  have dw : (2:ℤ)∣((m*H:ℕ):ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right even m)
  have dz := dvd_mul_of_dvd_left dm ((a:ℤ)-b)
  rw [acr_one_value,Nat.mul_one]
  apply acr_lower_form om dm dw (by omega)
  have nz : ((m:ℤ)-1)*((a:ℤ)-b)≠0 := mul_ne_zero (by omega) (by omega)
  omega

theorem acr_one_high (om : Odd m) (ml : 3≤m) (hb : H≤B) (bb : 2≤B)
    (large : 4*B≤q) (eq : q+2*H*1+2*p*b=1+B+2*B*1^2+2*p*a) :
    sldForm m 1 (m*B:ℕ) (m*H:ℕ) (acrL m 1 1 B H a b)≠0 := by
  have lt : b<a := Nat.lt_of_mul_lt_mul_left (a:=2*p) (by omega)
  have pos : 0<((m:ℤ)-1)*((a:ℤ)-b) := mul_pos (by omega) (by omega)
  have cmp : ((m*H:ℕ):ℤ)≤((m*B:ℕ):ℤ) := Int.ofNat_le.mpr (Nat.mul_le_mul_left m hb)
  rw [acr_one_value]
  exact acr_upper_one om (by positivity) cmp (by omega)

#print axioms acr_seq_mono
#print axioms acr_upper_one
#print axioms acr_one_value
#print axioms acr_one_low
#print axioms acr_one_high

end FiveSeedForest
