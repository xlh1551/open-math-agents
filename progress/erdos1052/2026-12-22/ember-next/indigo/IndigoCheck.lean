import HyssopPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

abbrev IndigoCases (c t p : ℕ) : Prop :=
  (t=18 ∧ c=15 ∧ p=2) ∨ (t=54 ∧ (p=6 ∨ p=2)) ∨
  (t=274 ∧ (p=2 ∨ p=0)) ∨ (t=11962 ∧ p=6)

abbrev IndigoCRT (z cap : ℕ) : Prop :=
  ∀ i : Fin 16, let c := i.val
    0<c → z%c=0 → z/c%4=2 → z/c≤cap →
    ∀ j : Fin 4, let A := j.val
      let E := (2^(A+4)+c)%120
      E%6=1 → E%5≠0 →
      ∀ l : Fin 8, let U := l.val
        U%2=1 → (z/c+xenonK E U)%120=2^((U+4-A)%4+4)%120 →
        IndigoCases c (z/c) ((U+E+8-2*A)%8)

def indigoTrial (w W cap a : ℕ) : Bool :=
  let M := 2^w
  let B := 2^W
  let t := yuccaQ M a
  let z := (t+M-3)%M
  let Q := 3+z
  let x := yuccaQ B Q
  a*t%M == 1 && ((x*Q%B == 1 && x%2 == 1 && !yuccaBits W (x-1)) || decide (IndigoCRT z cap))

def indigoRun (w W cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => indigoTrial w W cap a
  | n+1, a, b => indigoRun w W cap n a (2*b) && indigoRun w W cap (n-3) (a+15*b) (16*b)

def indigoCheck (w W cap : ℕ) : Bool := indigoRun w W cap (w-3) 1 8

theorem indigo_table : indigoCheck 9 14 32=true ∧ indigoCheck 10 24 64=true ∧
    indigoCheck 15 26 2048=true ∧ indigoCheck 16 36 4096=true ∧
    indigoCheck 20 37 1048576=true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms indigo_table

end FiveSeedForest
