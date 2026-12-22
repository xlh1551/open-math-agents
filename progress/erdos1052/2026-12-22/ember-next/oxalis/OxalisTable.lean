import OxalisLinks

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def oxalNext (C y j : ℕ) : ℕ :=
  ((if C=0 then y else C+239-y)+15*j)%240

def oxalStep (C b j : ℕ) : ℕ :=
  (if C=0 then j+b else 16+b-j)%16

def oxalMid (C b j : ℕ) : ℕ :=
  (if C=0 then j+b else 32-b-j)%16

def oxalBases (C : ℕ) : List ℕ :=
  if C=16 then [0,12] else if C=64 then [0,4,8,12] else [0,4,8,12,14]

theorem oxal_empty :
    ∀ C∈[0,16,32,64,128], ∀ b∈oxalBases C, ∀ j∈List.range 16, (b=14 ∨ j%2=1) →
    ∀ y∈oxalList,
    let y₁ := oxalNext C y j
    let j₁ := oxalStep C b j
    let y₂ := oxalNext C y₁ j₁
    let j₂ := oxalMid C b j₁
    let y₃ := oxalNext C y₂ j₂
    let j₃ := oxalStep C b j₂
    y₁∈oxalList → y₂∈oxalList → y₃∈oxalList → oxalNext C y₃ j₃∉oxalList := by
  decide +kernel

#print axioms oxal_empty

end FiveSeedForest
