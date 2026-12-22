import ThistleDigit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thistle_below (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y)
    (le : v+3≤j) (lim : v+3≤n) (dv : 2^(v+2)∣d-1) : False := by
  obtain ⟨b,hb⟩ := dv
  have eq := thistle_digit H T le lim (by omega)
  rw [hb,pow_add,pow_add,show (2:ℕ)^2=4 by decide,show (2:ℕ)^3=8 by decide,
    show 2^v*4*b*(d^2+d+1)+2^v=2^v*(4*(b*(d^2+d+1))+1) by ring] at eq
  exact thistle_forbid T.legal eq (Or.inl (by omega))

#print axioms thistle_below

end FiveSeedForest
