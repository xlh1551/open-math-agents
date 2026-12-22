import CassiaSeed

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem cassia_short (D : Data n S) (eq : padicValNat 2 n=4*53813-1) : False := by
  have start := cassia_seed D (by norm_num : Nat.Prime 174763) (by decide)
    (by rw [eq];decide +kernel)
  have last := cassia_next D (by norm_num) (by decide) start
    (by norm_num : Nat.Prime 43691) (by decide) (by decide)
  have ns : 43691∉S := by rcases D.shape with eq|eq <;> rw [eq] <;> decide
  exact bad_residue D (by norm_num) (by decide) (by decide) ns last

theorem cassia_three (D : Data n S) (eq : padicValNat 2 n=4*71741-1) : False := by
  have start := cassia_seed D (by norm_num : Nat.Prime 1753) (by decide)
    (by rw [eq];decide +kernel)
  have b := cassia_next D (by norm_num) (by decide) start
    (by norm_num : Nat.Prime 877) (by decide) (by decide)
  have c := cassia_next D (by norm_num) (by decide) b
    (by norm_num : Nat.Prime 439) (by decide) (by decide)
  exact D.noFive (cassia_next D (by norm_num) (by decide) c Nat.prime_five (by decide) (by decide))

#print axioms cassia_short
#print axioms cassia_three

end FiveSeedForest
