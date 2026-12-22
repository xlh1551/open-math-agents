import AniseThreshold

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def basilSteps (p x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => let a := basilSteps p x k; (a*a)%p

def basilChunks (p : ℕ) : ℕ → ℕ
  | 0 => 2
  | k+1 => basilSteps p (basilChunks p k) 128

def basilIter (p n : ℕ) := basilSteps p (basilChunks p (n/128)) (n%128)

theorem basil_steps (p x n : ℕ) :
    basilSteps p x n ≡ x^(2^n) [MOD p] := by
  induction n with
  | zero => rw [basilSteps,pow_zero,pow_one]
  | succ n ih =>
    rw [basilSteps,pow_succ,pow_mul,pow_two]
    unfold Nat.ModEq
    rw [Nat.mod_mod]
    exact ih.mul ih

theorem basil_chunks (p k : ℕ) :
    basilChunks p k ≡ 2^(2^(128*k)) [MOD p] := by
  induction k with
  | zero => rw [basilChunks,mul_zero,pow_zero,pow_one]
  | succ k ih =>
    rw [basilChunks,mul_add,mul_one,pow_add,pow_mul]
    exact (basil_steps _ _ _).trans (ih.pow _)

theorem basil_iter (p n : ℕ) :
    basilIter p n ≡ 2^(2^n) [MOD p] := by
  have h := (basil_steps p (basilChunks p (n/128)) (n%128)).trans
    ((basil_chunks p (n/128)).pow (2^(n%128)))
  rw [←pow_mul,←pow_add,Nat.div_add_mod] at h
  exact h

theorem basil_small (p x n : ℕ) (xp : x<p) : basilSteps p x n<p := by
  cases n with
  | zero => exact xp
  | succ n => rw [basilSteps];exact Nat.mod_lt _ (by omega)

theorem basil_iter_lt (pp : 2<p) (n : ℕ) : basilIter p n<p := by
  have lt (k : ℕ) : basilChunks p k < p := by
    induction k with
    | zero => exact pp
    | succ k ih => exact basil_small _ _ _ ih
  exact basil_small _ _ _ (lt _)

#print axioms basil_steps
#print axioms basil_chunks
#print axioms basil_iter
#print axioms basil_small
#print axioms basil_iter_lt

end FiveSeedForest
