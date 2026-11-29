import Mathlib.Data.Nat.Prime.Basic

namespace UnitaryPool

def knownValue (n : ℕ) : Bool :=
  [6,60,90,87360,146361946186458562560000].contains n

def testPower (X Y A : ℕ) : Bool :=
  let u := (2*Y-X)*A-X
  let num := X*(A+1)
  let B := num/u
  if 0<u ∧ num%u=0 ∧ B%2=1 ∧ B.gcd Y=1 then knownValue (A*B*Y) else true

def testPair (X Y : ℕ) : Bool :=
  decide (2*X*Y+X<2^107) && (List.range 107).all (fun j => testPower X Y (2^(j+1)))

def survey : List ℕ → ℕ → ℕ → Bool
  | [], X, Y => testPair X Y
  | p::ps, X, Y => survey ps X Y && survey ps (X*(p+1)) (Y*p)

theorem survey_step {p X Y : ℕ} {ps : List ℕ} (h0 : survey ps X Y=true)
    (h1 : survey ps (X*(p+1)) (Y*p)=true) : survey (p::ps) X Y=true := by
  rw [survey,h0,h1];rfl

end UnitaryPool
