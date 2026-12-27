import ZygadenusTest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zyg_three_beta (res : p%8=5) (A B : ℕ) :
    zygBeta 15 p A B=15*(((3*((A%8+8-B%8)%8))%8+7)%8+1) := by
  have gp : (15*p)%8=3 := by
    rw [Nat.mul_mod 15 p 8,res]
  have shift : (A+8-B%8)%8=(A%8+8-B%8)%8 := by
    omega
  rw [zygBeta,Nat.add_mod (15*p*(A+8-B%8)) 7 8,
    Nat.mul_mod (15*p) (A+8-B%8) 8,gp,shift]

theorem zyg_three_power_mod (big : 3≤b) : 2^b%8=0 :=
  Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 big)

theorem zyg_three_check (shape : r+4=3*p) (size : H*(1+2^u)+V+F≤H*Q)
    (width : u≤b) (budget : 2^b*H^2*3≤4096*c^2)
    (fst : c≤zygBeta 15 p F V) (snd : c≤zygBeta 15 p 0 (V+F)) :
    ZygCheck 15 p r u H V F Q := by
  have up : 2^u≤2^b := Nat.pow_le_pow_right (by decide) width
  have hr : r≤3*p := by omega
  have ratio (A B : ℕ) (floor : c≤zygBeta 15 p A B) :
      2^u*H^2*r≤4096*(zygBeta 15 p A B)^2*p := by
    calc
      2^u*H^2*r ≤ (2^b*H^2)*(3*p) := Nat.mul_le_mul (Nat.mul_le_mul_right (H^2) up) hr
      _ = (2^b*H^2*3)*p := (Nat.mul_assoc _ _ _).symm
      _ ≤ 4096*c^2*p := Nat.mul_le_mul_right p budget
      _ ≤ _ := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left floor 2))
  exact zyg_easy size (ratio F V fst) (ratio 0 (V+F) snd)

theorem zyg_three (res : p%8=5) (shape : r+4=3*p) (ou : u%2=1) :
    (u≤20 → ZygCheck 15 p r u (2^1) 1 (2^(1/2+(u+3)/2)) (2^42)) ∧
    (u≤24 → ZygCheck 15 p r u (2^(1-u)) (2^(u-1)) (2^(((1-u)+(u-1))/2+1)) (2^36*2^u)) := by
  constructor
  · intro cap
    have size : 2^1*(1+2^u)+1+2^(1/2+(u+3)/2)≤2^1*2^42 := by
      have up : 2^u≤2^20 := Nat.pow_le_pow_right (by decide) cap
      have fp : 2^(1/2+(u+3)/2)≤2^11 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    by_cases one : u=1
    · exact zyg_three_check (b:=1) (c:=15) shape size (by omega) (by decide)
        (zyg_beta_ge _ _ _ _) (zyg_beta_ge _ _ _ _)
    have fm : 2^(1/2+(u+3)/2)%8=0 := zyg_three_power_mod (by omega)
    have sm : (1+2^(1/2+(u+3)/2))%8=1 := by
      rw [Nat.add_mod,fm]
    have fst : zygBeta 15 p (2^(1/2+(u+3)/2)) 1=75 := by
      rw [zyg_three_beta res,fm]
    have snd : zygBeta 15 p 0 (1+2^(1/2+(u+3)/2))=75 := by
      rw [zyg_three_beta res,sm]
    exact zyg_three_check (b:=20) (c:=75) shape size cap (by decide) fst.ge snd.ge
  · intro cap
    rw [show 1-u=0 by omega,pow_zero,zero_add]
    have size : 1*(1+2^u)+2^(u-1)+2^((u-1)/2+1)≤1*(2^36*2^u) := by
      simpa only [pow_zero,zero_add] using
        (xrh_sum (i:=0) (k:=u-1) (u:=u) (Or.inl rfl) (by omega)).2
    by_cases one : u=1
    · exact zyg_three_check (b:=1) (c:=15) shape size (by omega) (by decide)
        (zyg_beta_ge _ _ _ _) (zyg_beta_ge _ _ _ _)
    have pair : 2^((u-1)/2+1)%8=2^(u-1)%8 ∧ (2^(u-1)+2^((u-1)/2+1))%8=0 := by
      by_cases two : u-1=2
      · rw [two]; decide
      have fm : 2^((u-1)/2+1)%8=0 := zyg_three_power_mod (by omega)
      have vm : 2^(u-1)%8=0 := zyg_three_power_mod (by omega)
      exact ⟨fm.trans vm.symm,by rw [Nat.add_mod,vm,fm]⟩
    have shift : 2^(u-1)%8+8-2^(u-1)%8=8 := by omega
    have fst : zygBeta 15 p (2^((u-1)/2+1)) (2^(u-1))=120 := by
      rw [zyg_three_beta res,pair.1,shift]
    have snd : zygBeta 15 p 0 (2^(u-1)+2^((u-1)/2+1))=120 := by
      rw [zyg_three_beta res,pair.2]
    exact zyg_three_check (b:=24) (c:=120) shape size cap (by decide) fst.ge snd.ge

#print axioms zyg_three_beta
#print axioms zyg_three_power_mod
#print axioms zyg_three_check
#print axioms zyg_three

end FiveSeedForest
