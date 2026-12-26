import ArbutusPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

-- T, l, E are the residues of t, h and e modulo 60, and s is a-t.
def btlLow (l T E j r : ℕ) : Bool :=
  [11,13].all fun p =>
    (2^j*(2^((2*l+T+58)%60)+2^((T+57)%60))+r+1)%p != (2^j*(2^E+1))%p

def btlStep (l T E s k r : ℕ) : Bool :=
  (List.range 4).all fun v =>
    let i := k+(v+1)
    let z := r/2^(3-v)
    nymHigh l (T+s+i) (2^(T+s+i)+z) && btlLow l T E (s+2+i) z

def btlResult (l T E s r : ℕ) : Bool :=
  ((r/256 == 0xf00000) && (s == 5 || (s == 0 && T%6 == 4 && l%6 == 1))) ||
  ((r/16 == 0xfffffff) && s == 1 && T == 59 && l == 1 && (E == 7 || E == 31 || E == 43))

def btlTree (l T E s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,r => btlResult l T E s r
  | n+1,k,r => [0,15].all fun b =>
      !(btlStep l T E s k (16*r+b)) || btlTree l T E s n (k+4) (16*r+b)

def btlTable (l : ℕ) : Bool :=
  (List.range 60).all fun T => (List.range 10).all fun w =>
    let E := 6*w+1;
    !((T%4 == 0 && E%4 == 1) || (T%4 == 3 && E%4 == 3)) ||
      [0,1,4,5].all fun s => (T+s)%4 != 0 ||
        !((List.range (s+3)).all fun i => btlLow l T E i 0) ||
        !(btlStep l T E s 0 15) || btlTree l T E s 7 4 15

set_option maxHeartbeats 16000000

theorem btl_row_1 : btlTable 1=true := by decide +kernel
theorem btl_row_13 : btlTable 13=true := by decide +kernel
theorem btl_row_17 : btlTable 17=true := by decide +kernel
theorem btl_row_29 : btlTable 29=true := by decide +kernel
theorem btl_row_37 : btlTable 37=true := by decide +kernel
theorem btl_row_41 : btlTable 41=true := by decide +kernel
theorem btl_row_49 : btlTable 49=true := by decide +kernel
theorem btl_row_53 : btlTable 53=true := by decide +kernel

#print axioms btl_row_1
#print axioms btl_row_13
#print axioms btl_row_17
#print axioms btl_row_29
#print axioms btl_row_37
#print axioms btl_row_41
#print axioms btl_row_49
#print axioms btl_row_53

end FiveSeedForest
