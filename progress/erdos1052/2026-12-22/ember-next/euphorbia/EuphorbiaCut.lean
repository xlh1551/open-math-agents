import EuphorbiaEven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem euphorbia_cut (ix : Ivy D) (lp : 1≤L) (ap : 1≤A) (atop : A≤2^(L-1))
    (hit : D+1+2^L*s ≡ A+2^L*2^k [MOD 2^L*2^(k+1)]) :
    ∃ x, Ivy x ∧ x+s ≡ 2^k [MOD 2^(k+1)] := by
  have red := hit.of_dvd (dvd_mul_right (2^L) (2^(k+1)))
  have lo : D+1 ≡ A [MOD 2^L] := Nat.ModEq.add_right_cancel
    ((dvd_mul_right (2^L) s).modEq_zero_nat.trans (dvd_mul_right _ _).zero_modEq_nat) red
  have low : D ≡ A-1 [MOD 2^L] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel ap]
  have small : A-1<2^L := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show L-1≤L by omega)
    omega
  have rm : D%2^L=A-1 := (show D%2^L=(A-1)%2^L from low).trans (Nat.mod_eq_of_lt small)
  have eq := Nat.mod_add_div D (2^L)
  rw [rm] at eq
  generalize D/2^L=x at eq
  have read : D/2^(L-1)=2*x := by
    rw [←eq,show 2^L=2^(L-1)*2 by rw [←pow_succ,Nat.sub_add_cancel lp],mul_assoc,
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (show A-1<2^(L-1) by omega),zero_add]
  refine ⟨x,lantana_cut ix read,?_⟩
  have id : D+1+2^L*s=A+2^L*(x+s) := by rw [mul_add];omega
  rw [id] at hit
  exact Nat.ModEq.mul_left_cancel' (by positivity) (Nat.ModEq.add_left_cancel' A hit)

#print axioms euphorbia_cut

end FiveSeedForest
