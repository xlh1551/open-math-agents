import YlangPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def ylangSlice (E D b N : ℕ) : Finset ℕ :=
  (range N).filter fun i => YlangBad (E+D*i) b

theorem ylang_length (pos : 0 < N)
    (bound : (ylangIndices E D b (Nat.log 2 N+1)).card^r ≤ 2^k*(2^(Nat.log 2 N+1))^c) :
    (ylangSlice E D b N).card^r ≤ 2^(k+c)*N^c := by
  have sub : ylangSlice E D b N ⊆ ylangIndices E D b (Nat.log 2 N+1) := by
    intro i hi
    obtain ⟨lt,bad⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp lt).trans
      (Nat.lt_pow_succ_log_self (by decide) N)), bad⟩
  apply (Nat.pow_le_pow_left (card_le_card sub) r).trans
  apply bound.trans
  have le : 2^(Nat.log 2 N+1) ≤ 2*N := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 pos.ne')
  rw [pow_add (2:ℕ) k c,mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

theorem ylang_any (pos : 0 < D) (E : ℕ) (np : 0 < N) (wide : 3*b ≤ 2*Nat.log 2 N) :
    (ylangSlice E D b N).card^18 ≤ 2^953*N^17 :=
  ylang_length (k:=936) np (ylang_progression pos E (by omega))

theorem ylang_even_step (pos : 0 < D) (E : ℕ) (np : 0 < N)
    (dv : 2^b ∣ D) (wide : b ≤ 2*Nat.log 2 N) :
    (ylangSlice E D b N).card^6 ≤ 2^317*N^5 :=
  ylang_length (k:=312) np (ylang_divisible pos E dv (by omega))

theorem ylang_short (pos : 0 < D) (E b : ℕ) (np : 0 < N) :
    (ylangSlice E D b N).card^18 ≤ 2^((52+b)*18+5)*N^5 :=
  ylang_length (k:=(52+b)*18) np (ylang_fixed pos E b _)

#print axioms ylang_length
#print axioms ylang_any
#print axioms ylang_even_step
#print axioms ylang_short

end FiveSeedForest
