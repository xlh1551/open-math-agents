import WeigelaCycle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def xanEnd (l w t k n : ℕ) : Bool :=
  decide (27≤k+t-1) && ((k+t-1)%4 == w) && (n%2 == 0) &&
    (decide (k<t+2) || n%8 == 0) &&
    [7,11,13,31,41].all fun r => nymSquare l t k n r

def xanNode (l w t k p n : ℕ) : Bool :=
  decide (p^2<2^(k+2)*(n+1)) && decide (2^(k+2)*n<(p+1)^2) &&
  endiveDigit (endiveDiff (2^(k+1)) (p+1)) &&
  (decide (k+1<t) || endiveDigit
    (endiveDiff (2^(k+1-t)*2^t+n) (2^(k+1-t)*(2^w+1)))) &&
  nymHigh l k p

def xanWalk (l w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, p, n => xanNode l w t k p n
  | r+1, k, p, n =>
    xanNode l w t k p n && (xanEnd l w t k n ||
      [0,1].any fun i => [0,1].any fun b => xanWalk l w t r (k+1) (2*p+i) (2*n+b))

def xanAll (w t : ℕ) : Bool :=
  (List.range 15).all fun b => (List.range 4).all fun i =>
    (List.range 4).all fun n => !(xanWalk (4*b+1) w t 42 2 (4+i) n)

set_option maxHeartbeats 12000000

theorem xan_ten_one : xanAll 1 10=true := by decide +kernel
theorem xan_ten_three : xanAll 3 10=true := by decide +kernel
theorem xan_eleven_one : xanAll 1 11=true := by decide +kernel
theorem xan_thirteen_three : xanAll 3 13=true := by decide +kernel
theorem xan_fourteen_one : xanAll 1 14=true := by decide +kernel
theorem xan_fourteen_three : xanAll 3 14=true := by decide +kernel

#print axioms xan_ten_one
#print axioms xan_ten_three
#print axioms xan_eleven_one
#print axioms xan_thirteen_three
#print axioms xan_fourteen_one
#print axioms xan_fourteen_three

end FiveSeedForest
