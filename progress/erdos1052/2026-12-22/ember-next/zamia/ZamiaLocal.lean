import YlangLength

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def zamiaMark (D E p x : ℕ) := zephyrDelta p 0 (x*D+E)
def zamiaWeight (D E p x : ℕ) : ℚ := 1/(p:ℚ)-zamiaMark D E p x

theorem zamia_periodic (D E p : ℕ) : ZephyrLocal p (zamiaWeight D E p) := by
  intro x y eq
  unfold zamiaWeight zamiaMark
  rw [zephyr_delta_local p 0 ((eq.mul_right D).add_right E)]

theorem zamia_mark (pp : p.Prime) (co : p.Coprime D) (E : ℕ) :
    ∑ x∈range p,zamiaMark D E p x=1 :=
  (zephyr_affine pp.pos co (zephyr_delta_local p 0) E).trans (zephyr_delta_sum pp.pos)

theorem zamia_zero (pp : p.Prime) (co : p.Coprime D) (E : ℕ) :
    ∑ x∈range p,zamiaWeight D E p x=0 := by
  have pos : (p:ℚ)≠0 := by exact_mod_cast pp.ne_zero
  unfold zamiaWeight
  rw [sum_sub_distrib,zamia_mark pp co,sum_const,card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ pos,sub_self]

theorem zamia_abs (pp : p.Prime) (D E x : ℕ) : |zamiaWeight D E p x|≤1 := by
  have hp : (1:ℚ)<p := by exact_mod_cast pp.one_lt
  have pos : 0<(p:ℚ) := by linarith
  have lo : (0:ℚ)≤1/p := by positivity
  have hi : (1:ℚ)/p≤1 := (div_le_iff₀ pos).mpr (by linarith)
  unfold zamiaWeight zamiaMark zephyrDelta
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem zamia_expand (D E p x : ℕ) :
    zamiaWeight D E p x*zamiaWeight D E p x =
      (1/(p:ℚ))^2+(1-2/(p:ℚ))*zamiaMark D E p x := by
  unfold zamiaWeight zamiaMark zephyrDelta
  split <;> ring

theorem zamia_second (pp : p.Prime) (co : p.Coprime D) (E : ℕ) :
    ∑ x∈range p,zamiaWeight D E p x*zamiaWeight D E p x ≤ 1 := by
  have pos : (p:ℚ)≠0 := by exact_mod_cast pp.ne_zero
  simp only [zamia_expand]
  rw [sum_add_distrib,←Finset.mul_sum,zamia_mark pp co,sum_const,card_range,nsmul_eq_mul]
  apply le_trans (b:=1-1/(p:ℚ)) (le_of_eq ?_) (sub_le_self _ (by positivity))
  field_simp
  ring

#print axioms zamia_periodic
#print axioms zamia_mark
#print axioms zamia_zero
#print axioms zamia_abs
#print axioms zamia_expand
#print axioms zamia_second

end FiveSeedForest
