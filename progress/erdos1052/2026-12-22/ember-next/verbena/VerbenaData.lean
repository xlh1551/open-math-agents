import VerbenaPosition

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Verbena (e d u k z n X : ℕ) : Prop where
  low : 8≤k
  even : k%2=0
  time : 4*k+13≤u
  gap : 2*k+8≤n
  bits : d-1=z+2^n*X
  height : 2^k≤2*z+1
  size : z<2^k
  zeros : z%8=0
  legal : Ivy z
  tail : Ivy X
  odd : Odd X
  avoid : ∀ p, VerbenaPrime p k → 8*p≤e → (∀ i, i≤k → ¬p∣z/2^i+1) ∧
    (∀ b : ℕ, ¬p∣2^b-X%2^b)
  test : ∀ I b x M, (z+1)*I ≡ 1 [MOD 2^64] → X ≡ x [MOD 2^b] →
    M≤2*k+8 → M≤b+verbenaV k z → M≤64 →
    yuccaBits M (((z+1)^3-1+2^(verbenaV k z)*I*x^2)%2^M)=true

theorem verbena_word_pair (legal : Ivy (d-1)) (bits : d-1=z+2^n*X)
    (small : z<2^k) (space : k<n) : Ivy z ∧ Ivy X := by
  have prev : z<2^(n-1) :=
    small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have pw : 2^n=2^(n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  refine ⟨verbena_word legal bits (by omega),lantana_cut legal (i:=n-1) ?_⟩
  rw [bits,pw,mul_assoc,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt prev,zero_add]

#print axioms verbena_word_pair

end FiveSeedForest
