import UlmusExpand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem ulmus_diagonal (pp : p.Prime) (unit : ¬(p:ℤ)∣f t)
    (endpt : ∀ i : ℕ, t < i → i≤2*t → (p:ℤ)∣f i) :
    ¬(p:ℤ)∣ulmusStar f f (2*t) := by
  have mem : t∈Finset.range (2*t+1) := mem_range.mpr (by omega)
  have rest : (p:ℤ)∣∑ i ∈ (Finset.range (2*t+1)).erase t, f i*f (2*t-i) := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨ne,inside⟩ := mem_erase.mp hi
    have le := mem_range.mp inside
    rcases lt_or_gt_of_ne ne with h|h
    · exact dvd_mul_of_dvd_right (endpt _ (by omega) (by omega)) _
    exact dvd_mul_of_dvd_left (endpt i h (by omega)) _
  unfold ulmusStar
  rw [←sum_erase_add _ _ mem,show 2*t-t=t by omega,dvd_add_right rest]
  exact fun h => ((Nat.prime_iff_prime_int.mp pp).dvd_mul.mp h).elim unit unit

theorem ulmus_later {ρ : ℤ} (pp : p.Prime) (pr : (p:ℤ)∣ρ) (pc : ¬(p:ℤ)∣γ)
    (unit : ¬(p:ℤ)∣ulmusCoeff α (β*ρ) γ t)
    (endpt : ∀ i : ℕ, t < i → i≤2*t+2 → (p:ℤ)∣ulmusCoeff α (β*ρ) γ i) : False := by
  let b := ulmusCoeff α (β*ρ) γ
  have hit := endpt (2*t+2) (by omega) le_rfl
  have eq := ulmus_coeff α (β*ρ) γ (2*t)
  dsimp only at eq
  rw [eq] at hit
  have left : (p:ℤ)∣-α*b (2*t+1) := dvd_mul_of_dvd_right (endpt _ (by omega) (by omega)) _
  have right : (p:ℤ)∣-(β*ρ)*b (2*t) :=
    dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_of_dvd_right pr β)) _
  have main := (dvd_add_left right).mp ((dvd_add_right left).mp hit)
  have nz := ulmus_diagonal pp unit (fun i a b => endpt i a (by omega))
  exact ((Nat.prime_iff_prime_int.mp pp).dvd_mul.mp main).elim pc nz

#print axioms ulmus_diagonal
#print axioms ulmus_later

end FiveSeedForest
