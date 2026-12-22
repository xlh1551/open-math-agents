import EndiveTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def endiveLift (a N r : ℕ) : Bool :=
  let y := (N+32768-yuccaQ 32768 a)%32768
  (List.range 15).all fun b =>
    let v := y+32768*b
    v%15 != r || (List.range 16).any fun i => !endiveDigit (v/2^i%15)

def endiveLifts : Bool :=
  (List.range 4096).all fun i =>
    let a := 1+8*i
    (!yuccaBits 15 (a-1)) ||
      (a*yuccaQ 32768 a%32768 == 1 && endiveLift a 8 3 &&
       endiveLift a 113 0 && endiveLift a 120 7 && endiveLift a 248 1)

theorem endive_lifts : endiveLifts=true := by decide +kernel

#print axioms endive_lifts

end FiveSeedForest
