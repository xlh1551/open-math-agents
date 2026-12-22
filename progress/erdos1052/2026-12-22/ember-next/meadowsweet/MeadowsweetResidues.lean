import MeadowsweetInterval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem meadow_residues (B : ℕ) (pos : 0<m) :
    ∃ t : ℕ, B<t ∧ m∣t ∧ ∀ i : ℕ, i<m → MeadowStrong (t+i) := by
  obtain ⟨x,big,run⟩ := meadow_runs B (2*m)
  have le := Nat.mod_lt x pos
  have base := Nat.div_add_mod x m
  refine ⟨m*(x/m+1),by rw [mul_add,mul_one];omega,dvd_mul_right _ _,?_⟩
  intro i sm
  rw [show m*(x/m+1)+i=x+(m-x%m+i) by rw [mul_add,mul_one];omega]
  intro n d S D free eq
  exact run (m-x%m+i) (by omega) D free eq

theorem meadow_sample :
    ∀ e : ℕ, 405348645978110491718181312≤e → e≤405348645978110491718181376 →
    MeadowStrong e := by
  have c : MeadowCenter 64 (54*16*primorial 64) 71 := by
    constructor <;> decide +kernel
  intro e l u
  have val : 54*16*primorial 64=101337161494527622929545280 := by decide +kernel
  rw [val] at c
  intro n d S D free eq
  exact meadow_interval c l u D free eq

#print axioms meadow_residues
#print axioms meadow_sample

end FiveSeedForest
