import UrsiniaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ursinia_band (legal : Ivy (d-1)) (dp : 0<d) (eq : d+L=2^u*Y)
    (odd : Odd Y) (ou : Odd u) (even : a%2=0) (pp : 3≤a) (le : a≤u)
    (sm : 2^a≤8*L) (big : L<2^a) :
    2*L<2^a ∧ (u-(a-1))%4=0 ∧ a+3≤u := by
  have h1 : 2^a=2^(a-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have h2 : 2^a=2^(a-2)*4 := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  have h3 : 2^a=2^(a-3)*8 := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  have oddm := Nat.odd_iff.mp ou
  have off : L<2^(a-1) := by
    by_contra! high
    have := ursinia_run legal dp high (by rw [Nat.sub_add_cancel (by omega)];exact big)
      eq odd (by omega)
    omega
  have first : 2^(a-2)≤L := by
    by_contra! low
    have := ursinia_run legal dp (show 2^(a-3)≤L by omega)
      (by rw [show a-3+1=a-2 by omega];exact low) eq odd (by omega)
    omega
  have := ursinia_run legal dp first
    (by rw [show a-2+1=a-1 by omega];exact off) eq odd (by omega)
  omega

#print axioms ursinia_band

end FiveSeedForest
