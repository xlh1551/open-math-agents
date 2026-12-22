import EustomaSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W K : ℕ}

theorem eust_lift (ow : Odd W) (id : K=2^v*W) :
    K^2 ≡ 2^(2*v) [MOD 2^(v+1+(v+1))] := by
  have rs : W^2 ≡ 1 [MOD 4] := by
    obtain ⟨w,rfl⟩ := ow
    rw [show (2*w+1)^2=4*(w^2+w)+1 by ring]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
  have aux := rs.mul_left' (2^(2*v))
  rw [id,mul_pow,←pow_mul,mul_comm v 2,show v+1+(v+1)=2*v+2 by omega,pow_add]
  rw [mul_one] at aux
  exact aux

theorem eust_remainder (pos : 1≤v) (ow : Odd W) (id : K=2^v*W)
    (cap : 2*K<2^(2*v)) (adj : T+1=K ∨ K+1=T) :
    ∃ L, 2*L<2^(v+1+(v+1)) ∧ 2^(v+1)∣L ∧
      L+1+K^2=2^(2*v)+T^2 ∧ T^2 ≡ L+1 [MOD 2^(v+1+(v+1))] := by
  have dv : 2^(v+1)∣2*K := by rw [id,pow_succ];exact ⟨W,by ring⟩
  have dd := pow_dvd_pow 2 (show v+1≤2*v by omega)
  have width : 2^(v+1+(v+1))=2^(2*v)*4 := by
    rw [show v+1+(v+1)=2*v+2 by omega,pow_add];rfl
  have existsL : ∃ L, 2*L<2^(v+1+(v+1)) ∧ 2^(v+1)∣L ∧ L+1+K^2=2^(2*v)+T^2 := by
    rcases adj with a|a
    · refine ⟨2^(2*v)-2*K,by omega,Nat.dvd_sub dd dv,?_⟩
      have sub := Nat.sub_add_cancel cap.le
      rw [←a] at sub ⊢
      nlinarith only [sub]
    · refine ⟨2^(2*v)+2*K,by omega,dvd_add dd dv,?_⟩
      rw [←a];ring
  obtain ⟨L,small,div,eq⟩ := existsL
  refine ⟨L,small,div,eq,?_⟩
  apply Nat.ModEq.add_right_cancel' (2^(2*v))
  rw [add_comm (T^2),←eq]
  exact (eust_lift ow id).add_left _

#print axioms eust_lift
#print axioms eust_remainder

end FiveSeedForest
