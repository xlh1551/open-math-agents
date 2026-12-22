import PoppyGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem poppy_square (eq : M*D^2+C=d*q) (sum : d+D=2^j) (pos : 0<M)
    (choice : M=1 ∨ M=2^u) (low : 2^a≤D) (prod : M*C=2^u) (shift : M*2^j=2^i) :
    ∃ z : ℕ, 2^a≤z ∧ z^2+4*2^u=4*q*2^i+q^2 ∧ z%2=q%2 ∧
      ∃ P : ℕ, (P=1 ∨ P=2^u) ∧ 2*P*d+z=2*2^i+q := by
  refine ⟨2*M*D+q,?_,?_,?_,M,choice,?_⟩
  · have := Nat.mul_le_mul_right D (show 1≤2*M by omega)
    rw [one_mul] at this;omega
  · rw [←prod,←shift,←sum]
    nlinarith only [congrArg (· * (4*M)) eq]
  · rw [mul_assoc];omega
  rw [←shift,←sum];ring

theorem poppy_root (H : KalmiaSide e d j h u q C) (ix : 2*i=e+u) :
    ∃ z : ℕ, 2^(j-h)≤z ∧ z^2+4*2^u=4*q*2^i+q^2 ∧ z%2=q%2 ∧
      ∃ P : ℕ, (P=1 ∨ P=2^u) ∧ 2*P*d+z=2*2^i+q := by
  rcases H with ⟨rfl,L⟩|⟨rfl,f,x,ux,W⟩
  · have := L.split
    exact poppy_square L.first (Nat.add_sub_of_le L.below.le) (by positivity) (Or.inr rfl) L.low
      (by rw [mul_one]) (by rw [←pow_add,show u+j=i by omega])
  have := W.split
  have := W.lt
  have first : 1*(2^j-d)^2+2^u=d*q := by rw [one_mul,ux];exact W.first
  exact poppy_square first (Nat.add_sub_of_le W.below.le) (by decide) (Or.inl rfl) W.low
    (by rw [one_mul]) (by rw [one_mul,show j=i by omega])

#print axioms poppy_square
#print axioms poppy_root

end FiveSeedForest
