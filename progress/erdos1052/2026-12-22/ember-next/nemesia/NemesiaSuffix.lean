import NemesiaWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def nemNode (N D i A B : ℕ) : Bool :=
  let M := 2^i
  ((A+1)*(M+N-B)%M == 1%M) && (decide (3 < i) || A == 0) &&
  lavDigit M A && lavDigit M B &&
  ((M-B)%11 != 0) && ((M-B)%13 != 0) && ((M-1-A+D)%11 != 0)

def nemSuffix (N D : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,A,B => !nemNode N D i A B
  | s+1,i,A,B => !nemNode N D i A B || [0,1].all fun b => [0,1].all fun c =>
      nemSuffix N D s (i+1) (A+2^i*b) (B+2^i*c)

def nemClear (N : ℕ) : Bool :=
  (List.range 11).all fun D => nemSuffix N D 82 0 0 0

set_option maxHeartbeats 20000000

theorem nem_clear_15376 : nemClear 15376=true := by decide +kernel
theorem nem_clear_30752 : nemClear 30752=true := by decide +kernel
theorem nem_clear_25088 : nemClear 25088=true := by decide +kernel
theorem nem_clear_50176 : nemClear 50176=true := by decide +kernel
theorem nem_clear_65041 : nemClear 65041=true := by decide +kernel

#print axioms nem_clear_15376
#print axioms nem_clear_30752
#print axioms nem_clear_25088
#print axioms nem_clear_50176
#print axioms nem_clear_65041

end FiveSeedForest
