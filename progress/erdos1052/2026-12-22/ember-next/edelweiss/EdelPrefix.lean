import EdelUnion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def edelPrefix (T : ℕ → ℕ) (X : ℕ) :=
  (edelAccum T (Nat.log 2 (X/100)+1)).filter (fun e => e≤X)

theorem edel_locate (T : ℕ → ℕ) (hi : e≤100*2^l) (away : e∉edelAccum T l) :
    ∃k,5≤k ∧ 100*2^k<e ∧ e≤200*2^k ∧ e∉edelBand (2^k) (T k) := by
  induction l with
  | zero =>
    rw [edelAccum,mem_range] at away
    omega
  | succ k ih =>
    rw [edelAccum] at away
    split at away
    · have le := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+1≤5)
      have mem (i : ℕ) : e∈edelAccum T i := by
        induction i with
        | zero => rw [edelAccum,mem_range];omega
        | succ i h => rw [edelAccum];split <;> first | exact h | exact mem_union_left _ h
      exact False.elim (away (mem k))
    rw [mem_union,not_or] at away
    by_cases old : e≤100*2^k
    · exact ih old away.1
    rw [pow_succ] at hi
    exact ⟨k,by omega,by omega,by omega,away.2⟩

theorem edel_block (T : ℕ → ℕ) (hi : e≤X) (away : e∉edelPrefix T X) :
    ∃k,5≤k ∧ 100*2^k<e ∧ e≤200*2^k ∧ Nat.log 2 e≤k+7 ∧ e∉edelBand (2^k) (T k) := by
  have big := Nat.lt_pow_succ_log_self (by decide : 1<2) (X/100)
  obtain ⟨k,hk,lo,up,out⟩ := edel_locate T
    (show e≤100*2^(Nat.log 2 (X/100)+1) by omega)
    (fun hit => away (mem_filter.mpr ⟨hit,hi⟩))
  have lg := Nat.log_lt_of_lt_pow (by omega : e≠0)
    (show e<2^(k+8) by rw [pow_add];have : 0<2^k := (by positivity);omega)
  exact ⟨k,hk,lo,up,by omega,out⟩

#print axioms edel_locate
#print axioms edel_block

end FiveSeedForest
