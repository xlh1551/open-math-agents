import HeatherChoice

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ixoraTest (D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, a, b, c, d =>
    let M := Nat.gcd (Nat.gcd b d) (2^244)
    (a^2+D)%M != (c+1)%M ||
    (if b≤d then
       ixoraTest D k a (2*b) c d && ixoraTest D k (a+15*b) (16*b) c d
     else
       ixoraTest D k a b c (2*d) && ixoraTest D k a b (c+15*d) (16*d))

theorem ixora_table : ∀ i : Fin 8, ixoraTest (2^(2*i.val+1)) 60 15 16 0 2=true := by
  decide +kernel

theorem ixora_check (ok : ixoraTest D k a b c d=true)
    (main : Y^2+D ≡ T+1 [MOD 2^244])
    (left : Ivy x) (right : Ivy y) (ey : Y=a+b*x) (et : T=c+d*y) : False := by
  induction k generalizing a b c d x y with
  | zero => simp [ixoraTest] at ok
  | succ k ih =>
    have ym : Y ≡ a [MOD b] := by
      rw [ey,add_comm]
      exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
    have tm : T ≡ c [MOD d] := by
      rw [et,add_comm]
      exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
    have lv := Nat.gcd_dvd_left (Nat.gcd b d) (2^244)
    have rv := Nat.gcd_dvd_right (Nat.gcd b d) (2^244)
    have yv := ym.of_dvd (lv.trans (Nat.gcd_dvd_left b d))
    have tv := tm.of_dvd (lv.trans (Nat.gcd_dvd_right b d))
    have same := ((yv.symm.pow 2).add_right D).trans ((main.of_dvd rv).trans (tv.add_right 1))
    unfold Nat.ModEq at same
    simp only [ixoraTest,same,bne_self_eq_false,Bool.false_or] at ok
    by_cases le : b≤d
    · rw [if_pos le,Bool.and_eq_true] at ok
      rcases yucca_split left with ⟨z,rfl,hit⟩|⟨z,rfl,hit⟩
      · exact ih ok.1 hit right (by rw [ey];ring) et
      exact ih ok.2 hit right (by rw [ey];ring) et
    rw [if_neg le,Bool.and_eq_true] at ok
    rcases yucca_split right with ⟨z,rfl,hit⟩|⟨z,rfl,hit⟩
    · exact ih ok.1 left hit ey (by rw [et];ring)
    exact ih ok.2 left hit ey (by rw [et];ring)

#print axioms ixora_table
#print axioms ixora_check

end FiveSeedForest
