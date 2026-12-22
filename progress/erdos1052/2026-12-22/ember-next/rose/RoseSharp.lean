import RoseAll

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rose_sharp (pos : 0<v) :
    ∃d f : ℕ,d*f=2^(5*v)+1 ∧ 1<d ∧ 1<f ∧ d=2^v+1 ∧
      elmDistance d (2^v)*2^v≤2^v ∧ elmDistance f (2^(4*v))*2^v≤2^(4*v) ∧
      ¬RoseException (5*v) d v v ∧ ¬RoseException (5*v) f (4*v) v ∧
      (2*v)^2=v*(5*v-v) ∧ (2*v)^2=(4*v)*(5*v-4*v) := by
  let X := (2:ℕ)^v
  have xl : 2≤X := Nat.pow_le_pow_right (by decide : 0<2) pos
  have ss : X^3+X≤X^4+X^2 := by
    have := Nat.pow_le_pow_right (by omega : 0<X) (show 3≤4 by decide)
    nlinarith
  let f := X^4+X^2-(X^3+X)+1
  have id : f+X^3+X=X^4+X^2+1 := by unfold f;omega
  have ell : X<X^2 := by nlinarith
  have mid := Nat.pow_le_pow_right (by omega : 0<X) (show 3≤4 by decide)
  have low := Nat.pow_le_pow_right (by omega : 0<X) (show 2≤3 by decide)
  have fd : elmDistance f (X^4)≤X^3 := by unfold elmDistance;omega
  have fourth : 2^(4*v)=X^4 := by unfold X;rw [mul_comm 4 v,pow_mul]
  refine ⟨X+1,f,?_,by omega,by omega,rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_comm 5 v,pow_mul]
    change (X+1)*f=X^5+1
    nlinarith only [id,congrArg (fun i => i*X) id]
  · change elmDistance (X+1) X*X≤X
    rw [show elmDistance (X+1) X=1 by unfold elmDistance;omega,one_mul]
  · rw [fourth]
    exact (Nat.mul_le_mul_right X fd).trans (pow_succ X 3).symm.le
  · rintro (⟨u,_,eq,⟨j,_⟩|⟨j,_⟩⟩|⟨ee,j,_,h⟩) <;> omega
  · rintro (⟨u,_,eq,⟨j,_⟩|⟨j,_⟩⟩|⟨ee,j,_,h⟩) <;> omega
  · rw [show 5*v-v=4*v by omega];ring
  rw [show 5*v-4*v=v by omega];ring

#print axioms rose_sharp

end FiveSeedForest
