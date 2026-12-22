import WaterlilyTop

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem waterlily_residue (H : Waterlily d j h m q) (close : (2^m-q)^2≤2^m) :
    q ≡ 2^m [MOD 15] := by
  have mp := H.high
  have qp := H.low
  let L := 2*(2^m+q)-1
  have scale : 2^m=4*2^(m-2) := by
    rw [show 4=2^2 by decide,←pow_add,show 2+(m-2)=m by omega]
  obtain ⟨lo,hi⟩ := waterlily_top scale H.upper (by omega) close (show L=2*(2^m+q)-1 from rfl)
  rw [←pow_succ'] at lo hi
  have cut := H.read (m+1) L (by omega) lo hi
  have md := waterlily_phase H (m+1)
  rw [Nat.ModEq,pow_succ' 2 m,←mul_assoc,←mul_assoc] at md
  rw [pow_succ' 2 m,←mul_assoc] at cut
  have eq : L+1=2*(2^m+q) := by unfold L;omega
  have ev : (d-1)/2^(j-h-(m+1))%2=0 := by
    rw [mul_comm (2^h) 2,mul_assoc] at cut
    omega
  have zero := nerine_fifteen (ixora_zero H.legal ev)
  rw [Nat.ModEq]
  omega

#print axioms waterlily_residue

end FiveSeedForest
