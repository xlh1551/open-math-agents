import AcrocliniumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_seq_base (J W : ℤ) (n : ℕ) :
    sldSeq J W (J-W) n=J^n+(W-J)^n := by
  induction n using sld_induct with
  | zero => norm_num [sldSeq]
  | one => rw [sldSeq];ring
  | step i ih ih' =>
    rw [sld_seq_step,ih',ih]
    simp only [pow_succ]
    ring

theorem acr_zero_form (J W : ℤ) (m : ℕ) : sldForm m 1 J W (J-W)=0 := by
  rw [sldForm,acr_seq_base,show -(J-W)=W-J by ring]
  ring

theorem acr_even_seq {W : ℤ} (dw : (2:ℤ)∣W) (J L : ℤ) (i : ℕ) :
    (2:ℤ)∣sldSeq J W L i := by
  induction i using sld_induct with
  | zero => exact dvd_refl _
  | one => exact dw
  | step n ih ih' =>
    rw [sld_seq_step]
    exact dvd_add (dvd_mul_of_dvd_right ih' _) (dvd_mul_of_dvd_right ih _)

theorem acr_difference {W : ℤ} (dw : (2:ℤ)∣W) (J L R : ℤ) (i : ℕ) :
    ∃ z : ℤ, sldSeq J W L i-sldSeq J W R i=2*(L-R)*z := by
  induction i using sld_induct with
  | zero => exact ⟨0,by simp [sldSeq]⟩
  | one => exact ⟨0,by simp [sldSeq]⟩
  | step n ih ih' =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ih'
    obtain ⟨c,hc⟩ := acr_even_seq dw J R n
    refine ⟨W*b+J*L*a+J*c,?_⟩
    rw [sld_seq_step,sld_seq_step]
    linear_combination W*hb+J*L*ha+J*(L-R)*hc

theorem acr_power_difference {x y : ℤ} (dx : (2:ℤ)∣x-1) (dy : (2:ℤ)∣y-1)
    (i : ℕ) : ∃ z : ℤ, y^i-x^i=(y-x)*((i:ℤ)+2*z) := by
  have even (n : ℕ) : (2:ℤ)∣y^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show y^(n+1)-1=y*(y^n-1)+(y-1) by ring]
      exact dvd_add (dvd_mul_of_dvd_right ih y) dy
  induction i with
  | zero => exact ⟨0,by simp⟩
  | succ i ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨a,ha⟩ := dx
    obtain ⟨b,hb⟩ := even i
    refine ⟨a*i+x*v+b,?_⟩
    rw [pow_succ,pow_succ]
    push_cast
    linear_combination x*hv+(y-x)*(i:ℤ)*ha+(y-x)*hb

theorem acr_lower_form {J W L : ℤ} (om : Odd m) (dj : (2:ℤ)∣J-1)
    (dw : (2:ℤ)∣W) (dl : (2:ℤ)∣L-1) (ne : L≠J-W) : sldForm m 1 J W L≠0 := by
  obtain ⟨a,ha⟩ := acr_difference dw J L (J-W) m
  obtain ⟨b,hb⟩ := acr_power_difference (x:=-(J-W)) (y:=-L) (by omega) (by omega) m
  have rel : sldForm m 1 J W L-sldForm m 1 J W (J-W) =
      -(L-(J-W))*((m:ℤ)+2*(a+b)) := by
    unfold sldForm
    linear_combination -ha+hb
  rw [acr_zero_form,sub_zero] at rel
  rw [rel]
  have odd := Nat.odd_iff.mp om
  exact mul_ne_zero (by omega) (by omega)

#print axioms acr_seq_base
#print axioms acr_zero_form
#print axioms acr_even_seq
#print axioms acr_difference
#print axioms acr_power_difference
#print axioms acr_lower_form

end FiveSeedForest
