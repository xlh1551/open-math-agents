import DelphiniumOdd

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem delphinium_compare (vp : 16≤V) (tp : 1≤T)
    (val : q=W+(1+V)) (wv : W=V^2*T) (rv : R=16*V^2*T^2)
    (mv : M=R+8*T*(V+1)) :
    ∃ N, N+3=M ∧ N^2*W<R^2*q ∧ R^2*q<(N+1)^2*W := by
  have pos : 0<W := by rw [wv];positivity
  have mp : 3≤M := by rw [mv];nlinarith only [tp,Nat.zero_le R,Nat.zero_le (T*V)]
  obtain ⟨N,eq⟩ := Nat.exists_eq_add_of_le mp
  have id : M^2=256*V^2*T^3*q+64*T^2*(V+1)^2 := by rw [mv,val,rv,wv];ring
  have lo : 4*M<64*T^2*(V+1)^2+4 := by
    rw [mv,rv]
    nlinarith only [Nat.mul_le_mul_left (V*T) tp,Nat.mul_le_mul_left T tp,
      Nat.zero_le (V*T),Nat.zero_le T]
  have hi : 64*T^2*(V+1)^2+9<6*M := by
    rw [mv,rv]
    nlinarith only [Nat.mul_le_mul_left (V*T^2) vp,Nat.mul_le_mul_left (T^2) vp,
      Nat.zero_le (T^2),Nat.zero_le (V*T),tp]
  rw [show R^2*q=256*V^2*T^3*q*W by rw [rv,wv];ring]
  refine ⟨N,by omega,Nat.mul_lt_mul_of_pos_right ?_ pos,Nat.mul_lt_mul_of_pos_right ?_ pos⟩
  · rw [eq] at id hi
    nlinarith only [id,hi]
  rw [eq] at id lo
  nlinarith only [id,lo]

#print axioms delphinium_compare

end FiveSeedForest
