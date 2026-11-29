import UnitaryPoolCheck

namespace UnitaryPool.Two

def availablePrimes : List ℕ := [3,5,7,11,19,79,157]

def hints (X Y : ℕ) : List ℕ :=
  availablePrimes.filter (fun p => decide (p∣X ∧ ¬p∣Y))

def testBlock (A T K Y B : ℕ) : Bool :=
  let u := K*B-T
  let num := T*(B+1)
  if u=0 ∨ num%u≠0 then true else
    let C := num/u
    if 1<C ∧ C%2=1 ∧ B.Coprime Y ∧ C.Coprime (B*Y)
    then knownValue (A*B*C*Y) else true

def testShort (limit : ℕ) (test : ℕ → Bool) : Bool :=
  (List.range ((limit+1)/2)).all (fun i => test (2*i+1) || decide (i=0))

def testPowers (p limit : ℕ) (test : ℕ → Bool) : Bool :=
  (List.range 24).all (fun i => decide (limit < p^(i+1)) || test (p^(i+1)))

def testAt (X Y A : ℕ) (forced : List ℕ) : Bool :=
  let T := (A+1)*X
  let H := 2*A*Y
  let K := H-T
  if K=0 ∨ H%(4*X.gcd (2^110))≠0 then true else
    let limit := (3*T)/K
    let check := testBlock A T K Y
    match forced with
    | p::q::_ => decide (limit<3^24) && testPowers p limit check && testPowers q limit check
    | _ => testShort limit check

def testTriple (X Y : ℕ) : Bool :=
  if 2*Y≤X then true else
    decide (2*(X*(7*X+1))*(Y*(7*X))+X*(7*X+1)<2^219) &&
    (List.range 219).all (fun j => testAt X Y (2^(j+1)) (hints X Y))

def survey : List ℕ → ℕ → ℕ → Bool
  | [], X, Y => testTriple X Y
  | p::ps, X, Y => survey ps X Y && survey ps (X*(p+1)) (Y*p)

theorem split {p X Y : ℕ} {ps : List ℕ} (h0 : survey ps X Y=true)
    (h1 : survey ps (X*(p+1)) (Y*p)=true) : survey (p::ps) X Y=true := by
  rw [survey,h0,h1];rfl

end UnitaryPool.Two
