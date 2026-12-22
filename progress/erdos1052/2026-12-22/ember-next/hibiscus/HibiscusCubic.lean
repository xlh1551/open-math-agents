import GardeniaRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_cubic {A P Q δ : ℕ} (shape : A=P^2*Q) (pos : 0<δ)
    (two : 1<P) (dv : A+δ∣P*A^3+1) :
    ∃K L : ℕ,0<K ∧ 0<L ∧ (A+δ)*K+1=P*δ^3 ∧ (A+δ)*L=δ^4+P*Q ∧
      K*δ+1=P*L ∧ δ^3=K*P*Q+L := by
  have big : 1<P*δ^3 := two.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have all : A+δ∣P*δ^3+P*A^3 := by
    apply (Nat.dvd_add_left (dvd_mul_left (A+δ) (P*δ*A))).mp
    rw [show P*δ^3+P*A^3+P*δ*A*(A+δ)=(A+δ)*(P*(δ^2+A^2)) by ring]
    exact dvd_mul_right _ _
  have hit : A+δ∣P*δ^3-1 := by
    apply (Nat.dvd_add_left dv).mp
    rwa [show P*δ^3-1+(P*A^3+1)=P*δ^3+P*A^3 by omega]
  obtain ⟨K,eq⟩ := hit
  have eqk : (A+δ)*K+1=P*δ^3 := by omega
  have kp : 0<K := by by_contra! no;rw [show K=0 by omega,mul_zero] at eqk;omega
  have rel : K*δ+1+P*(K*P*Q)=P*δ^3 := by rw [shape] at eqk;nlinarith only [eqk]
  have gt : K*P*Q<δ^3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le P)
    omega
  obtain ⟨L,el⟩ := Nat.exists_eq_add_of_le gt.le
  have eqm : K*δ+1=P*L := by rw [el,mul_add P] at rel;omega
  have eql : (A+δ)*L=δ^4+P*Q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<P by omega)
    rw [mul_left_comm,←eqm]
    nlinarith only [congrArg (fun z => z*δ) eqk,shape]
  exact ⟨K,L,kp,by omega,eqk,eql,eqm,el⟩

#print axioms hibiscus_cubic

end FiveSeedForest
