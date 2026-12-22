import UlmusInterval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

def ulmusSize (Q : ℕ) : ℕ → (ℕ → ℤ) → ℕ
  | 0, f => (f 0).natAbs
  | n+1,f => Q^(n+1)*(f 0).natAbs+ulmusSize Q n (ulmusTail f)

theorem ulmus_size (Q : ℕ) (xp : 0<X) (n : ℕ) (f : ℕ → ℤ) :
    (ulmusH Q X n f).natAbs≤ulmusSize Q n f*X^n := by
  induction n generalizing f with
  | zero => simp [ulmusH,ulmusSize]
  | succ n ih =>
    rw [ulmusH,ulmusSize,add_mul]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast]
    apply Nat.add_le_add (Nat.le_mul_of_pos_right _ (pow_pos xp _))
    rw [pow_succ,mul_comm X,←mul_assoc]
    exact Nat.mul_le_mul_right X (ih (ulmusTail f))

theorem ulmus_unit {ρ : ℤ} (pp : p.Prime) (pr : (p:ℤ)∣ρ) (px : ¬(p:ℤ)∣ξ)
    (n : ℕ) (no : ¬(p:ℤ)∣f n) : ¬(p:ℤ)∣ulmusH ρ ξ n f := by
  induction n generalizing f with
  | zero => exact no
  | succ n ih =>
    rw [ulmusH]
    have first : (p:ℤ)∣ρ^(n+1)*f 0 :=
      dvd_mul_of_dvd_left (pr.trans (dvd_pow_self _ (by omega))) _
    rw [dvd_add_right first]
    intro h
    exact ((Nat.prime_iff_prime_int.mp pp).dvd_mul.mp h).elim px
      (ih (f:=ulmusTail f) no)

#print axioms ulmus_size
#print axioms ulmus_unit

end FiveSeedForest
