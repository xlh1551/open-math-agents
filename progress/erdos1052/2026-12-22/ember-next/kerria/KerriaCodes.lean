import KerriaCRT

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kerria_codes (y : ℕ) :
    ∃ f : Finset ℕ → ℕ, ∀ S : Finset ℕ, S ⊆ Nat.primesLE y →
      f S<kerriaM y ∧ kerriaM y∣f S*(f S+1) ∧
      ∀ p ∈ Nat.primesLE y, (p∈S ↔ p∣f S) := by
  refine Classical.axiomOfChoice (r:=fun (S : Finset ℕ) (x : ℕ) => S ⊆ Nat.primesLE y →
    x<kerriaM y ∧ kerriaM y∣x*(x+1) ∧ ∀ p ∈ Nat.primesLE y, (p∈S ↔ p∣x)) ?_
  intro S
  by_cases sub : S ⊆ Nat.primesLE y
  · have eq : (∏ p ∈ S, p)*(∏ p ∈ Nat.primesLE y \ S, p)=primorial y := by
      rw [mul_comm,prod_sdiff sub,primorial_eq_prod_primesLE]
    obtain ⟨x,lt,l,r,dv⟩ := kerria_split eq
    refine ⟨x,fun _ => ⟨lt,dv,?_⟩⟩
    intro p hp
    constructor
    · intro hit
      exact (dvd_prod_of_mem id hit).trans l
    intro px
    by_contra no
    have other := (dvd_prod_of_mem id (mem_sdiff.mpr ⟨hp,no⟩)).trans r
    have one := (Nat.dvd_add_right px).mp other
    exact (Nat.mem_primesLE.mp hp).2.ne_one (Nat.dvd_one.mp one)
  exact ⟨0,fun h => (sub h).elim⟩

theorem kerria_lift (lt : x<M) (dv : M∣x*(x+1)) (hi : i<63) :
    let z := x+(i+1)*M
    0<z ∧ z<64*M ∧ M∣z*(z+1) := by
  intro z
  have low := Nat.mul_le_mul_right M (Nat.le_add_left 1 i)
  have top := Nat.mul_le_mul_right M (by omega : i+1≤63)
  refine ⟨by unfold z;omega,by unfold z;omega,?_⟩
  have eq : z ≡ x [MOD M] := by
    unfold z
    rw [add_comm]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_left _ _)
  exact Nat.modEq_zero_iff_dvd.mp ((eq.mul (eq.add_right 1)).trans
    (Nat.modEq_zero_iff_dvd.mpr dv))

theorem kerria_e_injective : Function.Injective kerriaE := by
  intro x y eq
  unfold kerriaE at eq
  rcases lt_trichotomy x y with h|h|h
  · have := Nat.pow_le_pow_left h.le 2
    omega
  · exact h
  have := Nat.pow_le_pow_left h.le 2
  omega

#print axioms kerria_codes
#print axioms kerria_lift
#print axioms kerria_e_injective

end FiveSeedForest
