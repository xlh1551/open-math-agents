import KnautiaTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem kna_short (pos : 1≤v) (sm : 2*v+1≤u) (sign : R=1 ∨ R= -1) :
    (2:ℤ)^u+(1-2^v*R)^2≤2*2^u+1 ∧
    (2:ℤ)^u+(1-2^v*R)^2 ≡ 1+2^u [ZMOD 8] := by
  have a : (2:ℤ)≤2^v := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) pos
  have b : (2:ℤ)^(2*v+1)≤2^u := pow_le_pow_right₀ (by decide) sm
  rw [pow_succ',mul_comm 2 v,pow_mul] at b
  constructor
  · rcases sign with rfl|rfl <;> nlinarith only [a,b]
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le pos
  have odd : Odd (1-(2:ℤ)^(1+z)*R) := by
    rw [pow_add,pow_one,mul_assoc]
    exact ⟨-(2^z*R),by ring⟩
  obtain ⟨y,hy⟩ := odd
  rw [hy,Int.modEq_iff_dvd]
  have ev : Even (y*(y+1)) := by
    rcases Int.even_or_odd y with he|ho
    · exact he.mul_right _
    exact (ho.add_odd (by decide : Odd (1:ℤ))).mul_left _
  obtain ⟨w,hw⟩ := ev
  exact ⟨-w,by linear_combination -4*hw⟩

theorem kna_residue (hit : (2:ℤ)^(e/2+k) ≡ R [ZMOD L])
    (md : (q:ℤ) ≡ 2^u+(1-2^t*(2^(e/2)))^2 [ZMOD L]) (shift : t=k+v) :
    (q:ℤ) ≡ 2^u+(1-2^v*R)^2 [ZMOD L] := by
  have eq : (2:ℤ)^t*2^(e/2)=2^v*2^(e/2+k) := by
    rw [←pow_add,←pow_add,show t+e/2=v+(e/2+k) by omega]
  rw [eq,sub_eq_add_neg] at md
  rw [sub_eq_add_neg]
  exact md.trans ((((hit.mul_left _).neg.add_left 1).pow 2).add_left _ )

#print axioms kna_short
#print axioms kna_residue

end FiveSeedForest
