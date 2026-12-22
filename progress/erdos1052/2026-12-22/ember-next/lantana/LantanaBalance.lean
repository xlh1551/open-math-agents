import LantanaRoom

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_balance (H : KalmiaSide e d j h u q C)
    (scale : 2*k+4*h=e+u) :
    0<C ∧ 3≤h ∧ h≤j ∧ d<2^j ∧ 2^(j-h)≤2^j-d ∧
    ∃ M, 0<M ∧ M*(2^(j-h))^2=2^j*2^k ∧
      2^j*q=M*(2^j-d)^2+(C+q*(2^j-d)) := by
  have link (M : ℕ) (lt : d<2^j) (main : M*(2^j-d)^2+C=d*q) :
      2^j*q=M*(2^j-d)^2+(C+q*(2^j-d)) := by
    rw [←add_assoc,main]
    nlinarith only [congrArg (q*·) (Nat.sub_add_cancel lt.le)]
  rcases H with ⟨rfl,H⟩|⟨rfl,f,x,rfl,H⟩
  · have split := H.split
    have hj := H.ha
    refine ⟨by decide,H.high,hj,H.below,H.low,2^u,by positivity,?_,link _ H.below H.first⟩
    rw [←pow_mul,←pow_add,←pow_add]
    congr 1
    omega
  have split := H.split
  have lt := H.lt
  have hj := H.hc
  refine ⟨by positivity,H.high,hj,H.below,H.low,1,by decide,?_,link _ H.below (by rw [one_mul,H.first])⟩
  rw [one_mul,←pow_mul,←pow_add]
  congr 1
  omega

#print axioms lantana_balance

end FiveSeedForest
