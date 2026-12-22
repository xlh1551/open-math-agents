import SennaCross

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ ξ η : ℤ} {f : ℕ → ℤ}

theorem senna_interval {ρ : ℤ} (pp : p.Prime) (odd : p≠2) (pr : (p:ℤ)∣ρ)
    (pc : ¬(p:ℤ)∣γ) (pa : ¬(p:ℤ)∣α) (β : ℤ) (mp : 0<m) :
    ∃ i : ℕ, m ≤ i ∧ i<2*m ∧ ¬(p:ℤ)∣ulmusCoeff α (β*ρ) γ i := by
  by_cases one : m=1
  · exact ⟨1,by omega,by omega,by rw [ulmus_one,dvd_neg];exact pa⟩
  let b := ulmusCoeff α (β*ρ) γ
  by_contra! all
  obtain ⟨i,im,hi,unit⟩ := ulmus_interval pp pr pc α β (m-1)
  have eq : i=m-1 := by
    by_contra ne
    exact unit (all i (by omega) (by omega))
  subst i
  let S := (range (m-1)).filter fun j => ¬(p:ℤ)∣b j
  have mem : (0:ℕ)∈S := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),?_⟩
    rw [show b 0=1 from ulmus_zero _ _ _]
    exact (Nat.prime_iff_prime_int.mp pp).not_dvd_one
  let j := S.max' ⟨0,mem⟩
  have jm : j∈S := max'_mem _ _
  obtain ⟨low,nz⟩ := mem_filter.mp jm
  have lt := mem_range.mp low
  apply senna_later pp odd pr pc lt nz unit
  intro i ji top ne
  by_cases large : m ≤ i
  · exact all i large (by omega)
  by_contra no
  have ii : i∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),no⟩
  exact ji.not_ge (le_max' _ i ii)

#print axioms senna_interval

end FiveSeedForest
