import ZephyrCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def zephyrOmit (g : ℕ) := 6*(g-4+(4-g))

noncomputable def zephyrDivisors (D g : ℕ) : Finset ℕ :=
  (Icc 1 D).filter fun b => Squarefree b ∧ Nat.Coprime b (zephyrOmit g)

theorem zephyr_valid (co : Nat.Coprime b (zephyrOmit g)) :
    ZephyrValid g b.primeFactors := by
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have np := pp.coprime_iff_not_dvd.mp (co.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  have np6 : ¬p∣6 := fun dvd => np (dvd_mul_of_dvd_left dvd _)
  have big : 4<p := by
    have two := pp.two_le
    by_contra! low
    interval_cases p
    · exact np6 (by decide)
    · exact np6 (by decide)
    · exact (by decide : ¬Nat.Prime 4) pp
  refine ⟨pp,big,?_⟩
  by_cases lo : g<4
  · rw [Nat.mod_eq_of_lt (lo.trans big)]
    omega
  intro eq
  have md : 4 ≡ g [MOD p] := by unfold Nat.ModEq;rw [Nat.mod_eq_of_lt big,eq]
  have dvd := (Nat.modEq_iff_dvd' (by omega : 4≤g)).mp md
  apply np
  unfold zephyrOmit
  rw [Nat.sub_eq_zero_of_le (by omega : 4≤g),add_zero]
  exact dvd_mul_of_dvd_right dvd _

theorem zephyr_one (pos : 0<D) (g : ℕ) : 1∈zephyrDivisors D g :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,pos⟩,squarefree_one,Nat.coprime_one_left _⟩

#print axioms zephyr_valid
#print axioms zephyr_one

end FiveSeedForest
