import CalendulaExample

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dog_early (first : 2^u*D^2+1=d*q)
    (eq : d=A+2^n*X) (gap : L+2*A=A^2*q) (time : 2*n+v=u) :
    d*(d+L)=2^(2*n)*(X^2+2^v*(A^2*D^2)) := by
  have pw : (2^n*X)^2=2^(2*n)*X^2 := by rw [mul_pow,←pow_mul,mul_comm n 2]
  have dp : d^2+A^2=2*A*d+2^(2*n)*X^2 := by rw [←pw,eq];ring
  have hit := congrArg (fun z => z*A^2) first
  have cost := congrArg (fun z => d*z) gap
  rw [mul_add (2^(2*n)),←mul_assoc (2^(2*n)) (2^v),←pow_add,time]
  nlinarith only [dp,hit,cost]

theorem dog_small (H : Sweetpea e d j h u g m q) (ap : 0 < A)
    (size : A ≤ 2^p) (cap : 4*p+g ≤ u) (room : u+g+4*p ≤ 4*n) :
    ∃ L, L+2*A=A^2*q ∧ L<2^(2*n) := by
  have sc := H.scale
  have grade := H.grade
  have gp := H.gap
  have qp := ginger_low H.lower (m:=m) (by omega) (by omega)
  have oq : 1<q := (Nat.one_le_pow _ _ (by decide : 0<2)).trans_lt qp
  obtain ⟨L,eq,_⟩ := tamarisk_small sc cap oq H.upper ap size
  have high := (Nat.mul_lt_mul_of_pos_left H.upper (by positivity : 0<A^2)).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 2))
  rw [←pow_mul,←pow_add] at high
  exact ⟨L,eq,lt_of_le_of_lt (by omega : L≤A^2*q)
    (high.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))⟩

#print axioms dog_early
#print axioms dog_small

end FiveSeedForest
