import AbutilonHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem abt_bits (rp : 0 < r) (factor : F*P^m<2^A)
    (width : X≤2^v) (bits : m*v+A≤Nat.log 2 r+m*c) :
    F*(P*X)^m < r*(2^c)^m := by
  rw [mul_pow P,←mul_assoc]
  calc
    _ ≤ F*P^m*(2^v)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width _)
    _ < 2^A*(2^v)^m := Nat.mul_lt_mul_of_pos_right factor (by positivity)
    _ = 2^(m*v+A) := by rw [←pow_mul,←pow_add];congr 1;ring
    _ ≤ 2^(Nat.log 2 r+m*c) := Nat.pow_le_pow_right (by decide) bits
    _ ≤ _ := by
      rw [pow_add,mul_comm m c,pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 rp.ne')

theorem abt_five (rp : 0 < r) (win :
    (2*j≤e ∧ 3*((u+1)/2)+31≤Nat.log 2 r) ∨ 3*u+31≤Nat.log 2 r ∨
    (e<2*j ∧ 15≤u ∧ 3*u≤Nat.log 2 r+4)) :
    ∃ c, AbtTest 3 5 3 r 1 (zphC e j u) u c := by
  have cost : 193*192^3 < (2:ℕ)^31 := by decide
  have big : 1≤2^((u+1)/2) := Nat.one_le_pow _ _ (by decide)
  have basic (v : ℕ) (width : max (zphC e j u) (2^((u+1)/2))≤2^v)
      (bits : 3*v+31≤Nat.log 2 r) : AbtTest 3 5 3 r 1 (zphC e j u) u 0 := by
    refine ⟨Or.inl rfl,Or.inl ⟨by decide,?_⟩⟩
    exact abt_bits (c:=0) rp cost width (by omega)
  rcases win with ⟨low,bits⟩|bits|⟨up,high,bits⟩
  · exact ⟨0,basic ((u+1)/2) (by rw [zphC,if_pos low,max_eq_right big]) bits⟩
  · refine ⟨0,basic u ?_ bits⟩
    have le : 2^((u+1)/2)≤2^u := Nat.pow_le_pow_right (by decide) (by omega)
    apply max_le _ le
    unfold zphC
    split <;> omega
  have cc : zphC e j u=2^u := by rw [zphC,if_neg up.not_ge]
  have scale : AbtScale 3 5 3 (zphC e j u) u 11 :=
    Or.inr ⟨cc,3,by decide,by omega,rfl⟩
  refine ⟨11,scale,Or.inr ⟨cc,by decide,by omega,?_⟩⟩
  have sharp : 64*192^3 < (2:ℕ)^29 := by decide
  exact abt_bits (c:=11) rp sharp (le_refl (2^u)) (by omega)

#print axioms abt_bits
#print axioms abt_five

end FiveSeedForest
