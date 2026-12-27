import QuesneliaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rdk_linear {B C E F N P T V a b g p q x : ZMod r}
    (z : q+V*x=1+B+2*C*x^2) (y : x^2+N*T=P*T) (d : 2*p=g)
    (f : T^2*q+E+p*b=T^2*(1+B)+2*C+F+p*a) :
    4*C*T^3*P+2*E+g*b = 4*C*T^3*N+4*C+2*F+g*a+2*V*T^2*x := by
  apply sub_eq_zero.mp
  calc
    _ = 2*(T^2*q+E+p*b-(T^2*(1+B)+2*C+F+p*a)) -
        2*T^2*(q+V*x-(1+B+2*C*x^2)) - 4*C*T^2*(x^2+N*T-P*T) +
        (a-b)*(2*p-g) := by ring
    _ = 0 := by rw [f,z,y,d];ring

theorem rdk_identity {J W T V x P N : ZMod r}
    (lin : J=W+2*V*T^2*x) (sign : x^2+N*T=P*T) :
    J^2+W^2+4*T^5*V^2*N=2*J*W+4*T^5*V^2*P := by
  apply sub_eq_zero.mp
  calc
    _ = 4*T^4*V^2*(x^2+N*T-P*T) := by rw [lin];ring
    _ = 0 := by rw [sign];ring

theorem rdk_eliminate (gap : 2*p=r+g) (md : q+V*x ≡ 1+B+2*C*x^2 [MOD r])
    (sign : x^2+N*T ≡ P*T [MOD r]) (eq : T^2*q+E+p*b=T^2*(1+B)+2*C+F+p*a) :
    let J := 4*C*T^3*P+2*E+g*b
    let W := 4*C*T^3*N+4*C+2*F+g*a
    r∣elmDistance (J^2+W^2+4*T^5*V^2*N) (2*J*W+4*T^5*V^2*P) := by
  intro J W
  have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr md
  have y := (ZMod.natCast_eq_natCast_iff _ _ _).mpr sign
  have d : ((2*p:ℕ):ZMod r)=(g:ZMod r) := by
    rw [gap,Nat.cast_add,ZMod.natCast_self,zero_add]
  have f := congrArg (fun k : ℕ => (k:ZMod r)) eq
  change ((T^2*q+E+p*b:ℕ):ZMod r)=((T^2*(1+B)+2*C+F+p*a:ℕ):ZMod r) at f
  have rel : J^2+W^2+4*T^5*V^2*N ≡ 2*J*W+4*T^5*V^2*P [MOD r] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold J W
    push_cast at z y d f ⊢
    exact rdk_identity (rdk_linear z y d f) y
  exact dvd_add rel.symm.dvd' rel.dvd'

#print axioms rdk_linear
#print axioms rdk_identity
#print axioms rdk_eliminate

end FiveSeedForest
