import ValerianUniform

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem valerian_large (base : 4≤a) (ka : 6*K≤a) (low : 2^(a-1)≤e)
    (wide : e≤3*j) (wa : w≤a) : K*w≤j := by
  have both : 2^(a-1)*2=2^a := by rw [←pow_succ,show a-1+1=a by omega]
  have high := valerian_growth base
  rw [sq] at high
  have aux := Nat.mul_le_mul ka wa
  rw [mul_assoc] at aux
  omega

theorem valerian_params (H : GingerRecord e d j h u g m q k) (res : e%6=1)
    (ep : 0<e) (short : u≤Nat.log 2 e+b)
    (low : a≤Nat.log 2 e+1) (high : Nat.log 2 e≤a+B)
    (large : B+b+3+2*K≤a) :
    k≤2^(b+1) ∧ ∃ r w : ℕ, u=a+r ∧ r≤B+b ∧ a=2*w+r+3 ∧ K≤w ∧ w≤a := by
  have klein := xenon_limit H.witness ep short
  have dist := H.dist
  have sp := H.witness.lower.split
  refine ⟨by rw [pow_succ];omega,?_⟩
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le (show a≤u by omega)
  exact ⟨r,(a-r-3)/2,eq,by omega,by omega,by omega,by omega⟩

#print axioms valerian_large
#print axioms valerian_params

end FiveSeedForest
