import XenonEndpoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- The final three digits can be the start of a longer run. -/
def yuccaBits : ℕ → ℕ → Bool
  | 0, _ | 1, _ | 2, _ | 3, _ => true
  | n+4, z => if z%2=0 then yuccaBits (n+3) (z/2)
      else z%16 == 15 && yuccaBits n (z/16)

/-- Arithmetic guesses are checked by multiplication before use. -/
def yuccaQ (W a : ℕ) : ℕ :=
  let z := a-1
  ((W+2-a%W)*(1+z^2)*(1+z^4)*(1+z^8))%W

def yuccaD (B q a : ℕ) : ℕ :=
  let r := a*(B+2-q*a%B)%B
  r*(B*B+2-q*r%(B*B)+B*r^2)%(B*B)

def yuccaTrial (u w a : ℕ) : Bool :=
  let W := 2^w
  let B := 2^u
  let q := yuccaQ W a
  let x := yuccaD B q a
  a*q%W == 1 && (q^2 ≤ 4*B || (x*q%(B*B) == (B*x^2+1)%(B*B) &&
    x%2 == 1 && !yuccaBits (u+u) (x-1)))

def yuccaRun (u w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => yuccaTrial u w a
  | n+1, a, b => yuccaRun u w n a (2*b) && yuccaRun u w (n-3) (a+15*b) (16*b)

def yuccaCheck (u w : ℕ) : Bool := yuccaRun u w (w-3) 1 8

theorem yucca_check_small : yuccaCheck 3 3 = true := by decide +kernel

#print axioms yucca_check_small

end FiveSeedForest
