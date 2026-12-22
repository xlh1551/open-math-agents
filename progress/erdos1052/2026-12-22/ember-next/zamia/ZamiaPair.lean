import ZamiaPeriods

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zamia_norm {S : Finset ℕ} (ok : ZamiaValid D S) (x : ℕ) :
    |zamiaForm S D E x|≤1 := by
  unfold zamiaForm
  rw [Finset.abs_prod]
  apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
  intro p hp
  exact zamia_abs (ok p hp).1 D E x

theorem zamia_correlation {S T : Finset ℕ} (hs : ZamiaValid D S)
    (ht : ZamiaValid D T) (N : ℕ) :
    let L := ∏p∈S∪T,p
    ∑ x∈range N, zamiaForm S D E (x+1)*zamiaForm T D E (x+1) ≤
      (N:ℚ)*(if S=T then 1/(L:ℚ) else 0)+L := by
  intro L
  have ok : ZamiaValid D (S∪T) := by
    intro p hp
    exact (mem_union.mp hp).elim (hs p) (ht p)
  have pos : 0<L := Finset.prod_pos fun p hp => (ok p hp).1.pos
  let f := fun x => zamiaForm S D E x * zamiaForm T D E x
  have per : ZephyrLocal L f := by
    intro x y eq
    unfold f
    rw [←zamia_pair,←zamia_pair S T D E y]
    exact zephyr_local_product (S:=S∪T) (f:=zamiaPair S T D E)
      (fun p _ _ _ h => congrArg₂ (·*·) (zamia_part_local S D E p h)
        (zamia_part_local T D E p h)) eq
  apply zephyr_tail (f:=f) pos per
  · intro x
    exact (le_abs_self _).trans (by
      unfold f
      rw [abs_mul]
      exact mul_le_one₀ (zamia_norm hs x) (abs_nonneg _) (zamia_norm ht x))
  · split <;> positivity
  split
  · next eq =>
      subst T
      have nz : (L:ℚ)≠0 := by positivity
      rw [mul_div_cancel₀ _ nz]
      unfold f L
      rw [union_idempotent]
      exact zamia_diagonal hs
  · next ne =>
      rw [mul_zero]
      exact (zamia_orthogonal E ne ok).le

def zamiaMass (b : ℕ) : ℚ := 1/(b:ℚ)

theorem zamia_pair_bound (hb : Squarefree b) (hc : Squarefree c)
    (sb : b≤X) (sc : c≤X) (gb : ZamiaValid D b.primeFactors)
    (gc : ZamiaValid D c.primeFactors) (N : ℕ) :
    ∑ x∈range N, zamiaForm b.primeFactors D E (x+1)*zamiaForm c.primeFactors D E (x+1) ≤
      (if b=c then (N:ℚ)*zamiaMass b else 0)+(X:ℚ)^2 := by
  have bp : b≠0 := hb.ne_zero
  have cp : c≠0 := hc.ne_zero
  have h := zamia_correlation (E:=E) gb gc N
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

#print axioms zamia_norm
#print axioms zamia_correlation
#print axioms zamia_pair_bound

end FiveSeedForest
