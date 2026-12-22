import SundewPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem sundew_near (bad : PoppyBad e d) (ep : e.Prime)
    (ap : 2≤a) (short : L<a) (near : elmDistance e (2^a)≤2^L) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    2*a+Nat.log 2 a≤u+g+2*L+Nat.log 2 (2*g+3)+67 := by
  have cap := Nat.pow_le_pow_right (by decide : 0<2) (show L≤a-1 by omega)
  have eq : 2^a=2^(a-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  unfold elmDistance at near
  apply sundew_prime (c:=(e:ℤ)-((2^a:ℕ):ℤ)) bad ep _ (by omega : ((e:ℤ)-((2^a:ℕ):ℤ)).natAbs≤2^L)
    ap (by omega)
  push_cast
  omega

theorem sundew_height (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (ap : 2≤a) (short : L<a) :
    let e := padicValNat 2 n
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    elmDistance e (2^a)≤2^L →
    u+g+2*L+Nat.log 2 (2*g+3)+67<2*a+Nat.log 2 a →
    4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e u g near narrow
  by_contra! fail
  exact narrow.not_ge (sundew_near (d:=d) ⟨n,S,D,free,rfl,fail⟩ ep ap short near)

#print axioms sundew_near
#print axioms sundew_height

end FiveSeedForest
