import NolanaStar

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ} {f g b M : ℕ → ℤ}

def nolanaE (f : ℕ → ℤ) (i : ℕ) := (i:ℤ)*f i

theorem nolana_product (f g : ℕ → ℤ) :
    nolanaE (ulmusStar f g) =
      fun i => ulmusStar (nolanaE f) g i+ulmusStar f (nolanaE g) i := by
  funext n
  unfold nolanaE ulmusStar
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [Int.natCast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

theorem nolana_double (b : ℕ → ℤ) (n : ℕ) :
    2*ulmusStar (nolanaE b) b n=(n:ℤ)*ulmusStar b b n := by
  have step := congrFun (nolana_product b b) n
  rw [nolana_symm b (nolanaE b)] at step
  exact (two_mul _).trans step.symm

theorem nolana_triple (b : ℕ → ℤ) (n : ℕ) :
    let M := ulmusStar b b
    3*ulmusStar (nolanaE M) b n=2*(n:ℤ)*ulmusStar M b n := by
  intro M
  have step := congrFun (nolana_product M b) n
  change (n:ℤ)*ulmusStar M b n = ulmusStar (nolanaE M) b n+ulmusStar M (nolanaE b) n at step
  have left : ulmusStar (nolanaE M) b n=2*ulmusStar M (nolanaE b) n := by
    have eq : nolanaE M=(fun i => 1*ulmusStar (nolanaE b) b i+1*ulmusStar (nolanaE b) b i) := by
      funext i
      rw [one_mul,←two_mul,nolana_double]
      rfl
    rw [eq,nolana_linear,nolana_assoc,nolana_symm (nolanaE b) (ulmusStar b b)]
    unfold M
    ring
  linear_combination left-2*step

#print axioms nolana_product
#print axioms nolana_double
#print axioms nolana_triple

end FiveSeedForest
