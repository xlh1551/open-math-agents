import AcaciaDistance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem acacia_sharp (large : 6≤u) :
    ∃d f : ℕ,d*f=2^(3*u)+1 ∧ 1<d ∧ 1<f ∧ d+2^u=2^(2*u)+1 ∧ f=2^u+1 ∧
      32*2^(3*u)*elmDistance f (2^u)^4<2^(4*u) ∧
      32*2^(3*u)*elmDistance d (2^(2*u))^4<2^(4*(2*u)) := by
  have size : 64≤2^u := Nat.pow_le_pow_right (by decide : 0<2) large
  have high : 2^u+1≤2^(2*u) := by
    rw [mul_comm 2 u,pow_mul]
    nlinarith only [size]
  let d := 2^(2*u)+1-2^u
  have link : d+2^u=2^(2*u)+1 := by unfold d;omega
  refine ⟨d,2^u+1,?_,by omega,by omega,link,rfl,?_,?_⟩
  · rw [mul_comm 3 u,pow_mul]
    rw [mul_comm 2 u,pow_mul] at link
    nlinarith only [link,congrArg (fun x => x*2^u) link]
  · rw [show elmDistance (2^u+1) (2^u)=1 by unfold elmDistance;omega,one_pow,mul_one,
      show 4*u=u+3*u by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have le : elmDistance d (2^(2*u))≤2^u := by unfold elmDistance;omega
  apply (Nat.mul_le_mul_left (32*2^(3*u)) (Nat.pow_le_pow_left le 4)).trans_lt
  rw [←pow_mul, mul_assoc,←pow_add,show 4*(2*u)=u+(3*u+u*4) by omega,pow_add 2 u]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

#print axioms acacia_sharp

end FiveSeedForest
