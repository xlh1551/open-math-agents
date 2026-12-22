import ZelkovaCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] quillAll

theorem zelk_count (pos : 0 < D) (E : ℕ) (tp : 1 ≤ T)
    (limit : ∀ M : ℕ, 0 < M → M < 2^(w+2*A+2) → M.divisors.card ≤ T) :
    33^(w+A+4)*(zelkSlice E D A (2^w)).card ≤
      2^52*((w+1)*(A+1)*T)*40^(w+A+4) := by
  have step := ylang_step pos
  have pad : 1 ≤ (w+1)*(A+1)*T := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos w) (Nat.succ_pos A)) tp
    simpa using h
  by_cases room : padicValNat 2 D ≤ A
  · have cap := zelk_cover step room E limit
    have slack : 33^(w+A+4) ≤ ((w+1)*(A+1)*T)*40^(w+A+4) :=
      (Nat.pow_le_pow_left (by decide : 33 ≤ 40) _).trans (Nat.le_mul_of_pos_left _ pad)
    apply (Nat.mul_le_mul_left _ cap).trans
    rw [mul_add,mul_one,←mul_assoc]
    apply (Nat.add_le_add slack (Nat.mul_le_mul_right T (zelk_codes A w))).trans
    calc
      _ = (1+4*776057)*((w+1)*(A+1)*T)*40^(w+A+4) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have sub : zelkSlice E D A (2^w) ⊆ ylangIndices E D A w := by
    intro i hi
    obtain ⟨lt,bad⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨lt,zelk_weaken bad⟩
  have bound := ylang_bound step E A w
  rw [min_eq_right (by omega),Nat.sub_self,add_zero] at bound
  have base := (Nat.mul_le_mul_left _ (card_le_card sub)).trans bound
  rw [pow_add (33:ℕ) (w+A) 4,mul_right_comm,pow_add (40:ℕ) (w+A) 4,←mul_assoc]
  exact Nat.mul_le_mul (base.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pad)))
    (by decide)

#print axioms zelk_count

end FiveSeedForest
