import VeronicaPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem veronica_height (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (oa : Odd A) (oc : Odd C)
    (ac : A≤2^L) (cc : C≤2^L) :
    let e := padicValNat 2 n
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    elmDistance (A*e) (C*2^a)≤2^L →
    u+g+4*L+3*Nat.log 2 (2*g+3*L+3)+163<2*a+3*Nat.log 2 a →
    4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e u g near narrow
  by_contra! fail
  let c := ((A*e:ℕ):ℤ)-((C*2^a:ℕ):ℤ)
  have rep : (A:ℤ)*e=C*2^a+c := by unfold c;push_cast;ring
  have co : c.natAbs≤2^L := by unfold c;unfold elmDistance at near;omega
  exact narrow.not_ge (veronica_prime (d:=d) ⟨n,S,D,free,rfl,fail⟩ ep rep co oa oc ac cc)

#print axioms veronica_height

end FiveSeedForest
