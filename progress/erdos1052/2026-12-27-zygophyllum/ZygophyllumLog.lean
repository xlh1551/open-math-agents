import ZygophyllumHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zph_log (rp : 0 < r) (factor : (5+4*2^m)*(4*m*Z)^m<2^A)
    (hc : ZphScale m C u c) (width : max C (2^((u+1)/2))≤2^v)
    (bits : m*v+A≤Nat.log 2 r+m*c) : ZphRadius m r Z C u c := by
  refine ⟨hc,?_⟩
  rw [mul_pow (4*m*Z),←mul_assoc]
  calc
    _ ≤ (5+4*2^m)*(4*m*Z)^m*(2^v)^m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width _)
    _ < 2^A*(2^v)^m := Nat.mul_lt_mul_of_pos_right factor (by positivity)
    _ = 2^(m*v+A) := by rw [←pow_mul,←pow_add];congr 1;ring
    _ ≤ 2^(Nat.log 2 r+m*c) := Nat.pow_le_pow_right (by decide) bits
    _ ≤ _ := by
      rw [pow_add,mul_comm m c,pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 rp.ne')

theorem zph_three (rp : 0 < r) (win :
    (2*j≤e ∧ 3*((u+1)/2)+16≤Nat.log 2 r) ∨ 3*u+16≤Nat.log 2 r ∨
    (e<2*j ∧ 9≤u ∧ 3*u≤Nat.log 2 r+2)) :
    ∃ c, ZphRadius 3 r 1 (zphC e j u) u c := by
  have cost : (5+4*2^3)*(4*3*1)^3 < (2:ℕ)^16 := by decide
  have big : 1≤2^((u+1)/2) := by exact Nat.one_le_pow _ _ (by decide)
  have width : max (zphC e j u) (2^((u+1)/2))≤2^u := by
    have le : 2^((u+1)/2)≤2^u := Nat.pow_le_pow_right (by decide) (by omega)
    apply max_le _ le
    unfold zphC
    split <;> omega
  rcases win with ⟨low,bits⟩|bits|⟨up,high,bits⟩
  · have lo : max (zphC e j u) (2^((u+1)/2))≤2^((u+1)/2) := by
      rw [zphC,if_pos low,max_eq_right big]
    exact ⟨0,zph_log rp cost (Or.inl rfl) lo (by omega)⟩
  · exact ⟨0,zph_log rp cost (Or.inl rfl) width (by omega)⟩
  have scale : ZphScale 3 (zphC e j u) u 6 :=
    Or.inr ⟨by rw [zphC,if_neg up.not_ge],high,Or.inr ⟨rfl,by decide⟩⟩
  exact ⟨6,zph_log rp cost scale width (by omega)⟩

#print axioms zph_log
#print axioms zph_three

end FiveSeedForest
