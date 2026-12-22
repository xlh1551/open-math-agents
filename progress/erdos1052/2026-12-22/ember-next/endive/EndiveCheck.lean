import DillEndpoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def endiveDiff (U V : ℕ) := (U%15+15-V%15)%15
def endiveDigit (z : ℕ) : Bool := z == 0 || z == 1 || z == 3 || z == 7

def endiveHigh (p : ℕ) : Bool :=
  (List.range 9).all fun i => endiveDigit (endiveDiff (2^(i+1)) (p/2^(8-i)+1))

def endiveY (w t n c : ℕ) : ℕ :=
  endiveDiff (2^c*2^t+n/2^(9-t-c)) (2^c*(2^w+1))

def endiveSuffix (N y : ℕ) : Bool :=
  N%8 == 0 || ((N%8 == 1 || N%8 == 5 || N%8 == 7) && y == 0) ||
    ((N%8 == 2 || N%8 == 6) && y == 1) || (N%8 == 4 && y == 3)

def endiveLow (w t n : ℕ) : Bool :=
  let N := n/2^(9-t)
  let y := endiveY w t n 0
  endiveSuffix N y &&
    (List.range (10-t)).all fun c => endiveDigit (endiveY w t n c)

def endiveKeep (w t n : ℕ) : Bool :=
  (w == 3 && ((t == 3 && (n == 64 || n == 71)) ||
             (t == 6 && (n == 70 || n == 71)) || (t == 7 && n == 64))) ||
  (t == 8 && ((w == 1 && n == 64) || (w == 3 && (n == 226 || n == 241)))) ||
  (t == 9 && ((w == 1 && (n == 64 || n == 241)) || n == 248))

def endiveTest (p n : ℕ) : Bool :=
  decide ((p+1)^2≤1024*n) || (List.range 10).all fun t =>
    [1,3].all fun w => !endiveLow w t n || endiveKeep w t n

def endiveCheck : Bool :=
  (List.range 256).all fun i =>
    let p := 256+i
    (!endiveHigh p) || (endiveTest p (p^2/1024) && endiveTest p (p^2/1024+1))

theorem endive_check : endiveCheck=true := by decide +kernel

#print axioms endive_check

end FiveSeedForest
