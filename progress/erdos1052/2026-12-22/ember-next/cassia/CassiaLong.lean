import CassiaShort

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem cassia_start_prime : Nat.Prime 353647013617 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=39)
    (fs:=[(2,4),(3,2),(13,1),(433,1),(436291,1)])
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num1

theorem cassia_middle_prime : Nat.Prime 176823506809 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=39)
    (fs:=[(2,3),(3,2),(13,1),(433,1),(436291,1)])
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num1

theorem cassia_long {S : Finset ℕ} (D : Data n S) (eq : padicValNat 2 n=4*109073-1) :
    False := by
  have start := cassia_seed D cassia_start_prime (by decide) (by rw [eq];decide +kernel)
  have b := cassia_next D cassia_start_prime (by decide) start cassia_middle_prime
    (by decide) (by decide)
  exact D.noFive (cassia_next D cassia_middle_prime (by decide) b Nat.prime_five
    (by decide) (by decide))

#print axioms cassia_start_prime
#print axioms cassia_middle_prime
#print axioms cassia_long

end FiveSeedForest
