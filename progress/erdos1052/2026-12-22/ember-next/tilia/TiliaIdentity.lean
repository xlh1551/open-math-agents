import TiliaPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tilia_identity (am : A+1=2*B) :
    A*(2*(2*B*T))+T=A^2*T+4*(B^2*T) := by
  have id := congrArg (fun k : ℕ => k^2*T) am
  have mul := congrArg (fun k : ℕ => A*k*T) am
  nlinarith only [id,mul]

theorem tilia_phase (D : Waterlily d j h m q) (am : A+1=2*B) (vr : 2^v=2*B*T)
    (sum : V+(X+A^2*T)=A*2^h*2^v) (dv : 15∣V) :
    X+T ≡ 4*(B^2*T) [MOD 15] := by
  have eq := (waterlily_phase D v).mul_left A
  rw [←mul_assoc,←sum,vr] at eq
  have add := eq.add_right T
  rw [tilia_identity am,Nat.ModEq] at add
  rw [Nat.ModEq]
  omega

theorem tilia_exception (h : q+T ≡ 4*((2^a)^2*T) [MOD 15])
    (sc : 2^w=(2^a)^2*T) (nz : q%15≠0) :
    a%2=0 ∧ q ≡ 3*2^w [MOD 15] := by
  have eq : 2^w=2^(2*a)*T := by rw [mul_comm 2 a,pow_mul,sc]
  have md := Nat.mul_mod (2^(2*a)) T 15
  rw [←eq,nerine_cycle (2*a)] at md
  rw [←sc,Nat.ModEq] at h
  unfold Nat.ModEq
  rcases (by omega : 2*a%4=0 ∨ 2*a%4=2) with val|val <;>
    rw [val] at md <;> norm_num at md <;> omega

#print axioms tilia_identity
#print axioms tilia_phase
#print axioms tilia_exception

end FiveSeedForest
