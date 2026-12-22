import UlmusProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

def ulmusCoeff (α β γ : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => -α
  | n+2 => -α*ulmusCoeff α β γ (n+1)+
      (γ*(∑ i ∈ range (n+1), ulmusCoeff α β γ (min i n)*ulmusCoeff α β γ (n-i))+
       (-β)*ulmusCoeff α β γ n)
termination_by n => n
decreasing_by all_goals omega

theorem ulmus_zero (α β γ : ℤ) : ulmusCoeff α β γ 0=1 := by rw [ulmusCoeff]

theorem ulmus_one (α β γ : ℤ) : ulmusCoeff α β γ 1= -α := by rw [ulmusCoeff]

theorem ulmus_coeff (α β γ : ℤ) (n : ℕ) :
    let b := ulmusCoeff α β γ
    b (n+2)= -α*b (n+1)+(γ*ulmusStar b b n + (-β)*b n) := by
  intro b
  change ulmusCoeff α β γ (n+2)=_
  rw [ulmusCoeff]
  have eq : (∑ i ∈ range (n+1), b (min i n)*b (n-i)) = ulmusStar b b n := by
    apply sum_congr rfl
    intro i hi
    rw [min_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
  exact congrArg (fun z => -α*b (n+1)+(γ*z+(-β)*b n)) eq

#print axioms ulmus_zero
#print axioms ulmus_one
#print axioms ulmus_coeff

end FiveSeedForest
