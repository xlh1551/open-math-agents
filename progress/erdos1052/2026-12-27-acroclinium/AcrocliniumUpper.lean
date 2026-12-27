import AcrocliniumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_upper_shift {m t D B H a b : ℤ} (ml : 3≤m) (tp : 0≤t)
    (td : t≤D^2) (dp : 2≤D) (bp : 0≤B) (hb : H≤B)
    (ma : 2*a≤m*H) (mb : 2*b≤H) (ap : 0≤a) (bb : 0≤b) :
    m*B≤m*(B*D^2-H*D)+(m-t)*(a-b) := by
  have mp : 0≤m := by omega
  have low : 2*D≤D^2 := by nlinarith
  have width : 2≤D^2-2 := by omega
  have base := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb
    (show 0≤D by omega)) mp
  have sq := mul_le_mul_of_nonneg_left low (mul_nonneg mp bp)
  have gap : 0≤(D^2-2)*(m*B)+2*(m-t)*(a-b) := by
    rcases le_total t m with le|le
    · have span : m-t≤(D^2-2)*m := by nlinarith only [mp,tp,width]
      have bound := mul_le_mul_of_nonneg_right span bp
      have err := mul_le_mul_of_nonneg_left (show -B≤2*(a-b) by omega) (sub_nonneg.mpr le)
      linarith only [bound,err]
    have span : t-m≤D^2-2 := by omega
    have bound := mul_le_mul_of_nonneg_right span (mul_nonneg mp bp)
    have right : 2*(a-b)≤m*B := by have := mul_le_mul_of_nonneg_left hb mp;omega
    have err := mul_le_mul_of_nonneg_left right (sub_nonneg.mpr le)
    linarith only [bound,err]
  linarith only [base,sq,gap]

theorem acr_upper_form {T J W L : ℤ} (om : Odd m) (tp : 2≤T)
    (jp : 0<J) (wp : 0≤W) (jl : J≤L) : sldForm m T J W L≠0 := by
  have lp := jp.trans_le jl
  have seq := sld_seq_nonneg jp.le wp lp.le m
  have lt : L^m<T^2*L^m :=
    lt_mul_of_one_lt_left (pow_pos lp m) (by nlinarith)
  have le : J^m≤L^m := pow_le_pow_left₀ jp.le jl m
  apply ne_of_lt
  unfold sldForm
  rw [om.neg_pow]
  linarith only [le,lt,mul_nonneg (show 0≤T by omega) seq]

theorem acr_upper_large (om : Odd m) (ml : 3≤m) (td : t≤D^2) (dp : 2≤D)
    (bp : 0 < B) (hb : H≤B) (mag : 2*a≤m*H ∧ 2*b≤H) :
    sldForm m D (m*B:ℕ) (m*H:ℕ) (acrL m t D B H a b)≠0 := by
  have mp : 0 < m := by omega
  apply acr_upper_form om (by omega) (by positivity) (by positivity)
  unfold acrL
  push_cast
  exact acr_upper_shift (by omega) (by positivity) (by exact_mod_cast td)
    (by omega) (by positivity) (by omega) (by exact_mod_cast mag.1)
    (by exact_mod_cast mag.2) (by positivity) (by positivity)

#print axioms acr_upper_shift
#print axioms acr_upper_form
#print axioms acr_upper_large

end FiveSeedForest
