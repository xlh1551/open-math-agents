import AsterAffine

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aster_correlation {S T : Finset ℕ} (hs : ZephyrValid g S)
    (ht : ZephyrValid g T) (u N : ℕ) :
    let L := ∏p∈S∪T,p
    ∑ x∈range N, zephyrForm S g ((x+1)*12+u)*zephyrForm T g ((x+1)*12+u) ≤
      (N:ℚ)*(if S=T then (2:ℚ)^S.card/L else 0)+L := by
  intro L
  have ok : ZephyrValid g (S∪T) := by
    intro p hp
    exact (mem_union.mp hp).elim (hs p) (ht p)
  have pos : 0<L := Finset.prod_pos fun p hp => (ok p hp).1.pos
  let f := fun x => zephyrForm S g x * zephyrForm T g x
  have per : ZephyrLocal L f := by
    intro x y eq
    unfold f
    rw [←zephyr_pair,←zephyr_pair S T g y]
    exact zephyr_local_product (S:=S∪T) (f:=zephyrPair S T g)
      (fun p _ _ _ h => congrArg₂ (·*·) (zephyr_part_local S g p h)
        (zephyr_part_local T g p h)) eq
  apply aster_tail (f:=f) pos (aster_coprime ok) per
  · intro x
    exact (le_abs_self _).trans (by
      unfold f
      rw [abs_mul]
      exact mul_le_one₀ (zephyr_norm hs x) (abs_nonneg _) (zephyr_norm ht x))
  · split <;> positivity
  split
  · next eq =>
      subst T
      have nz : (L:ℚ)≠0 := by positivity
      rw [mul_div_cancel₀ _ nz]
      unfold f L
      rw [union_idempotent]
      exact zephyr_diagonal hs
  · next ne =>
      rw [mul_zero]
      exact (zephyr_orthogonal ne ok).le

theorem aster_pair_bound (hb : Squarefree b) (hc : Squarefree c)
    (sb : b≤D) (sc : c≤D) (gb : ZephyrValid g b.primeFactors)
    (gc : ZephyrValid g c.primeFactors) (u N : ℕ) :
    ∑ x∈range N, zephyrForm b.primeFactors g ((x+1)*12+u)*zephyrForm c.primeFactors g ((x+1)*12+u) ≤
      (if b=c then (N:ℚ)*zephyrMass b else 0)+(D:ℚ)^2 := by
  have bp : b≠0 := hb.ne_zero
  have cp : c≠0 := hc.ne_zero
  have h := aster_correlation gb gc u N
  dsimp only at h
  apply h.trans
  apply add_le_add
  · by_cases eq : b=c
    · subst c
      rw [if_pos rfl,if_pos rfl,union_idempotent,Nat.prod_primeFactors_of_squarefree hb]
      exact le_rfl
    have diff : b.primeFactors≠c.primeFactors := by
      intro e
      apply eq
      rw [←Nat.prod_primeFactors_of_squarefree hb,←Nat.prod_primeFactors_of_squarefree hc,e]
    rw [if_neg diff,if_neg eq,mul_zero]
  · rw [←Nat.primeFactors_mul bp cp]
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero bp cp)) (Nat.prod_primeFactors_dvd (b*c))
    rw [pow_two]
    exact_mod_cast le.trans (Nat.mul_le_mul sb sc)

#print axioms aster_correlation
#print axioms aster_pair_bound

end FiveSeedForest
