import GingerResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def hyssopTrial (w W a : ℕ) : Bool :=
  let M := 2^w
  let B := 2^W
  let t := yuccaQ M a
  let z := (M+3-t)%M
  let Q := B+3-z
  let x := yuccaQ B Q
  a*t%M == 1 && (z == 2 || (x*Q%B == 1 && x%2 == 1 && !yuccaBits W (x-1)))

def hyssopRun (w W : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => hyssopTrial w W a
  | n+1, a, b => hyssopRun w W n a (2*b) && hyssopRun w W (n-3) (a+15*b) (16*b)

def hyssopCheck (w W : ℕ) : Bool := hyssopRun w W (w-3) 1 8

theorem hyssop_table : hyssopCheck 9 15=true ∧ hyssopCheck 10 25=true ∧
    hyssopCheck 15 26=true ∧ hyssopCheck 20 37=true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms hyssop_table

end FiveSeedForest
