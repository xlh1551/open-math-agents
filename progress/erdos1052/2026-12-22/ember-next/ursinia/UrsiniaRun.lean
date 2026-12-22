import UrsiniaPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ursinia_run (legal : Ivy (d-1)) (dp : 0<d)
    (sm : 2^i≤L) (big : L<2^(i+1)) (eq : d+L=2^u*Y)
    (odd : Odd Y) (le : i+1≤u) : (u-(i+1))%4=0 := by
  obtain ⟨y,rfl⟩ := odd
  let b := 2^(u-(i+1)+1)*(2*y+1)
  have prod : 2^i*b=d+L := by
    unfold b
    rw [←mul_assoc,←pow_add,show i+(u-(i+1)+1)=u by omega,eq]
  have more : 2≤b := by
    unfold b
    rw [pow_succ',mul_assoc]
    have : 0<2^(u-(i+1))*(2*y+1) := by positivity
    omega
  rw [pow_succ] at big
  have step : d-1=(2*2^i-1-L)+2^i*(b-2) := by
    have pl := Nat.mul_le_mul_left (2^i) more
    rw [Nat.mul_sub  _ b 2]
    omega
  apply lantana_run (i:=i) (y:=y) legal
  change (d-1)/2^i+2=b
  rw [step,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega)]
  omega

#print axioms ursinia_run

end FiveSeedForest
