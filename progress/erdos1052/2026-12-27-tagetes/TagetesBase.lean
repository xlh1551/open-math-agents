import SolidagoDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def tgtK (m : ℕ) : ℕ := if 4∣m then m/4 else m/2

def tgtF (m : ℕ) : ℕ := if 4∣m then 1 else 2

def tgtSign (i T : ℕ) : ℤ := if i=0 then (T:ℤ) else -(T:ℤ)

def tgtL (m g C H T a b i : ℕ) : ℤ :=
  ((tgtK m*C*T^2:ℕ):ℤ) - tgtSign i (tgtK m*H*T) -
    ((tgtF m*g*a:ℕ):ℤ) + ((tgtF m*g*b:ℕ):ℤ)

def tgtDelta (m g C H T a b i j : ℕ) : ℕ :=
  (sldForm m (tgtSign j T) (tgtK m*C:ℕ) (tgtK m*H:ℕ) (tgtL m g C H T a b i)).natAbs

theorem tgt_norm (em : Even m) :
    m*tgtF m=4*tgtK m ∧ 0<tgtF m ∧ tgtF m≤2 ∧ tgtK m≤m := by
  have := Nat.even_iff.mp em
  unfold tgtF tgtK
  split <;> omega

theorem tgt_abs (i T : ℕ) : (tgtSign i T).natAbs=T := by
  unfold tgtSign
  split <;> simp

#print axioms tgt_norm
#print axioms tgt_abs

end FiveSeedForest
