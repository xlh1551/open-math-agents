import RanunculusWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ ξ η : ℤ} {f : ℕ → ℤ}

theorem senna_cross (pp : p.Prime) (odd : p≠2) (first : ¬(p:ℤ)∣f j)
    (last : ¬(p:ℤ)∣f t) (jt : j<t)
    (zero : ∀ i, j < i → i≤t+j → i≠t → (p:ℤ)∣f i) :
    ¬(p:ℤ)∣ulmusStar f f (t+j) := by
  let S := range (t+j+1)
  have tm : t∈S := mem_range.mpr (by omega)
  have jm : j∈S.erase t := mem_erase.mpr ⟨jt.ne,mem_range.mpr (by omega)⟩
  have rest : (p:ℤ)∣∑ i ∈ (S.erase t).erase j, f i*f (t+j-i) := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨nj,inside⟩ := mem_erase.mp hi
    obtain ⟨nt,mem⟩ := mem_erase.mp inside
    have le := mem_range.mp mem
    by_cases low : i<j
    · exact dvd_mul_of_dvd_right (zero _ (by omega) (by omega) (by omega)) _
    exact dvd_mul_of_dvd_left (zero _ (by omega) (by omega) nt) _
  unfold ulmusStar
  rw [←sum_erase_add _ _ tm,←sum_erase_add _ _ jm,add_assoc,dvd_add_right rest,
    show t+j-j=t by omega,show t+j-t=j by omega,mul_comm (f t),←two_mul]
  have pr := Nat.prime_iff_prime_int.mp pp
  intro dv
  rcases pr.dvd_mul.mp dv with h|h
  · exact odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (by exact_mod_cast h))
  exact (pr.dvd_mul.mp h).elim first last

theorem senna_later {ρ : ℤ} (pp : p.Prime) (odd : p≠2) (pr : (p:ℤ)∣ρ)
    (pc : ¬(p:ℤ)∣γ) (jt : j<t) (first : ¬(p:ℤ)∣ulmusCoeff α (β*ρ) γ j)
    (last : ¬(p:ℤ)∣ulmusCoeff α (β*ρ) γ t)
    (zero : ∀ i, j < i → i≤t+j+2 → i≠t → (p:ℤ)∣ulmusCoeff α (β*ρ) γ i) : False := by
  let b := ulmusCoeff α (β*ρ) γ
  have hit := zero (t+j+2) (by omega) le_rfl (by omega)
  have eq := ulmus_coeff α (β*ρ) γ (t+j)
  dsimp only at eq
  rw [eq] at hit
  have left : (p:ℤ)∣-α*b (t+j+1) :=
    dvd_mul_of_dvd_right (zero _ (by omega) (by omega) (by omega)) _
  have right : (p:ℤ)∣-(β*ρ)*b (t+j) :=
    dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_of_dvd_right pr β)) _
  have main := (dvd_add_left right).mp ((dvd_add_right left).mp hit)
  have nz := senna_cross pp odd first last jt (fun i a h ne => zero i a (by omega) ne)
  exact ((Nat.prime_iff_prime_int.mp pp).dvd_mul.mp main).elim pc nz

#print axioms senna_cross
#print axioms senna_later

end FiveSeedForest
