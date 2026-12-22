import IrisForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_divisor (legal : Ivy (d-1)) (big : 1<d) (odd : Odd (a+c))
    (dvd : d∣2^(a+c)+1) (lt : a<c) (bd : elmDistance d (2^a)*2^h≤2^a) :
    4*h*(a+2*c)<c*(5*a+c) := by
  obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le lt.le
  obtain ⟨he,main⟩ := iris_ivy legal big odd dvd (by omega : a+c=2*a+u) bd
  have p : (a+c-4*h)+4*h=a+c := by omega
  subst c
  nlinarith only [main,congrArg (fun z => (3*(a+(a+u))+u)*z) p]

open FiveNoFive FiveSuccessorCatalog

theorem iris_bound {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (lo : 2*bayWidth d≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let h := bayHeight d
    let u := elmDistance e (2*bayWidth d)
    2*u^2<(3*e+u)*(e+4-4*h) := by
  obtain ⟨F,m,_,val,_,mm,least,prime,w,cost,_⟩ := camellia_decode D free
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have dv : F.value∣2^(padicValNat 2 n)+1 := by rw [val];exact free.2.1
  rw [w] at lo
  dsimp only
  rw [cost,w]
  exact iris_narrow F mm least prime odd dv lo

#print axioms iris_divisor
#print axioms iris_bound

end FiveSeedForest
