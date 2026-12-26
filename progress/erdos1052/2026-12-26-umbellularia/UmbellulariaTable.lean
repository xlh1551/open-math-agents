import UmbellulariaPeriodic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def umbCell (b l E : ℕ) : Bool :=
  let T := (b-2)%60
  (!(umbLong false l E T (min (b-4) 51) 0 1) ||
    (!(umbLong true l E T 51 0 1) && !(umbRoot l E b) && !(umbRoot l E (b+60))))

def umbRow (b : ℕ) : Bool :=
  (List.range 15).all fun i => (List.range 5).all fun j =>
    umbCell b (4*i+1) (12*j+7)

set_option maxHeartbeats 26000000

theorem umb_row_26 : umbRow 26=true := by decide +kernel
theorem umb_row_30 : umbRow 30=true := by decide +kernel
theorem umb_row_34 : umbRow 34=true := by decide +kernel
theorem umb_row_38 : umbRow 38=true := by decide +kernel
theorem umb_row_42 : umbRow 42=true := by decide +kernel

#print axioms umb_row_26
#print axioms umb_row_30
#print axioms umb_row_34
#print axioms umb_row_38
#print axioms umb_row_42

end FiveSeedForest
