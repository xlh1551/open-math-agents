import ProteaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qsn_linear {B C E F N P T V a b g p q x : ZMod r}
    (z : q+V*x=1+B+2*C*x^2) (y : T*x^2+N=P) (d : 2*p+g=0)
    (f : q+E+8*p*b=1+B+2*C*T^2+F+8*p*a) :
    4*C*T^3+2*T*F+8*g*T*b+4*C*N+2*T*V*x = 2*T*E+8*g*T*a+4*C*P := by
  apply sub_eq_zero.mp
  calc
    _ = -2*T*(q+E+8*p*b-(1+B+2*C*T^2+F+8*p*a)) +
        2*T*(q+V*x-(1+B+2*C*x^2)) + 4*C*(T*x^2+N-P) +
        8*T*(b-a)*(2*p+g) := by ring
    _ = 0 := by rw [f,z,y,d];ring

theorem qsn_identity {J W T V x P N : ZMod r}
    (lin : J+2*T*V*x=W) (sign : T*x^2+N=P) :
    J^2+W^2+4*T*V^2*N=2*J*W+4*T*V^2*P := by
  rw [←lin,←sign]
  ring

theorem qsn_eliminate (gap : r=2*p+g) (md : q+V*x ≡ 1+B+2*C*x^2 [MOD r])
    (sign : T*x^2+N ≡ P [MOD r]) (eq : q+E+8*p*b=1+B+2*C*T^2+F+8*p*a) :
    let J := 4*C*T^3+2*T*F+8*g*T*b+4*C*N
    let W := 2*T*E+8*g*T*a+4*C*P
    r∣elmDistance (J^2+W^2+4*T*V^2*N) (2*J*W+4*T*V^2*P) := by
  intro J W
  have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr md
  have y := (ZMod.natCast_eq_natCast_iff _ _ _).mpr sign
  have d : ((2*p+g:ℕ):ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr ⟨1,by omega⟩
  have f := congrArg (fun k : ℕ => (k:ZMod r)) eq
  change ((q+E+8*p*b:ℕ):ZMod r)=((1+B+2*C*T^2+F+8*p*a:ℕ):ZMod r) at f
  have rel : J^2+W^2+4*T*V^2*N ≡ 2*J*W+4*T*V^2*P [MOD r] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold J W
    push_cast at z y d f ⊢
    exact qsn_identity (qsn_linear z y d f) y
  exact dvd_add rel.symm.dvd' rel.dvd'

#print axioms qsn_linear
#print axioms qsn_identity
#print axioms qsn_eliminate

end FiveSeedForest
