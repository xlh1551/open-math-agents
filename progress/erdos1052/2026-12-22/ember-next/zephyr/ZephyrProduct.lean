import ZephyrAffine

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zephyr_local_product {S : Finset ℕ} {f : ℕ → ℕ → ℚ}
    (per : ∀p∈S, ZephyrLocal p (f p)) :
    ZephyrLocal (∏p∈S,p) (fun x => ∏p∈S,f p x) := by
  intro x y eq
  exact prod_congr rfl fun p hp => per p hp (eq.of_dvd (dvd_prod_of_mem (fun q : ℕ => q) hp))

theorem zephyr_product (S : Finset ℕ) (f : ℕ → ℕ → ℚ)
    (prime : ∀p∈S, Nat.Prime p) (per : ∀p∈S, ZephyrLocal p (f p)) :
    ∑ x∈range (∏p∈S,p), ∏p∈S,f p x = ∏p∈S, ∑ x∈range p,f p x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have ps : ∀q∈S, Nat.Prime q := fun q hq => prime q (mem_insert_of_mem hq)
    have fs : ∀q∈S, ZephyrLocal q (f q) := fun q hq => per q (mem_insert_of_mem hq)
    have pp := prime p (mem_insert_self _ _)
    have cop : Nat.Coprime p (∏q∈S,q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes pp (ps q hq)).mpr (fun h => hp (h.symm ▸ hq))
    simp only [prod_insert hp]
    rw [zephyr_combine pp.pos cop (per p (mem_insert_self _ _)) (zephyr_local_product fs),
      ih ps fs]

#print axioms zephyr_local_product
#print axioms zephyr_product

end FiveSeedForest
