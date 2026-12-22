import VeronicaNear

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c : ℤ}

theorem veronica_prime (bad : PoppyBad e d) (ep : e.Prime)
    (rep : (A:ℤ)*e=C*2^a+c) (co : c.natAbs≤2^L)
    (oa : Odd A) (oc : Odd C) (ac : A≤2^L) (cc : C≤2^L) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    2*a+3*Nat.log 2 a≤u+g+4*L+3*Nat.log 2 (2*g+3*L+3)+163 := by
  intro u g
  have mono := Nat.log_mono_right (b:=2) (by omega : 2*g+3≤2*g+3*L+3)
  by_cases small : a≤L ∨ a<2
  · have := uvularia_easy (u:=u) (g:=g) small
    omega
  by_cases far : a+2≤u
  · have hit := uvularia_prime bad ep rep co oa oc ac cc (Or.inl far)
    change 2*a+3*Nat.log 2 a≤u+g+4*L+3*Nat.log 2 (2*g+3)+163 at hit
    omega
  obtain ⟨m,q,k,H,_⟩ := dog_prime bad ep
  obtain ⟨_,atop,cap⟩ := veronica_near bad H rep co oa oc ac (by omega) (by omega) (by omega)
  have := Nat.log_mono_right (b:=2) (by omega : a≤2*g+3*L+3)
  omega

#print axioms veronica_prime

end FiveSeedForest
