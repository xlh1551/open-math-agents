import GardeniaIvy

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_divisor (legal : Ivy (d-1)) (big : 1<d) (odd : Odd (a+c))
    (dvd : d∣2^(a+c)+1) (lt : a<c) (bd : elmDistance d (2^a)*2^h≤2^a) :
    2*h*(3*a+c)<a*(a+3*c) := by
  obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le lt.le
  obtain ⟨he,main⟩ := gardenia_ivy legal big odd dvd (by omega : a+c=2*a+u) bd
  have link : 2*(a+c)-u=3*a+c := by omega
  rw [link] at main
  have p : (a+c-4*h)+4*h=a+c := by omega
  subst c
  nlinarith only [main,congrArg (fun z => (3*a+(a+u))*z) p]

#print axioms gardenia_divisor

end FiveSeedForest
