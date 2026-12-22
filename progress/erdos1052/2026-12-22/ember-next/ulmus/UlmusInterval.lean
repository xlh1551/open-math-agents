import UlmusDiagonal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem ulmus_interval {ρ : ℤ} (pp : p.Prime) (pr : (p:ℤ)∣ρ)
    (pc : ¬(p:ℤ)∣γ) (α β : ℤ) (M : ℕ) :
    ∃ n : ℕ, M≤n ∧ n≤2*M ∧ ¬(p:ℤ)∣ulmusCoeff α (β*ρ) γ n := by
  let b := ulmusCoeff α (β*ρ) γ
  let S := (range (2*M+1)).filter fun i => ¬(p:ℤ)∣b i
  have mem : (0:ℕ)∈S := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),?_⟩
    rw [show b 0=1 from ulmus_zero _ _ _]
    exact (Nat.prime_iff_prime_int.mp pp).not_dvd_one
  let t := S.max' ⟨0,mem⟩
  have tm : t∈S := max'_mem _ _
  obtain ⟨lt,unit⟩ := mem_filter.mp tm
  refine ⟨t,?_,Nat.le_of_lt_succ (mem_range.mp lt),unit⟩
  by_contra! bad
  apply ulmus_later pp pr pc unit
  intro i high low
  by_contra no
  have im : i∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),no⟩
  exact high.not_ge (le_max' S i im)

#print axioms ulmus_interval

end FiveSeedForest
