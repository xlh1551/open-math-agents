import QuamoclitRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem qm_shift (cut : (d-1)/2^t=2^L*V/A) (il : i≤L) :
    (d-1)/2^(t+(L-i))=2^i*V/A := by
  rw [pow_add,←Nat.div_div_eq_div_mul,cut,Nat.div_div_eq_div_mul,mul_comm A,
    ←Nat.div_div_eq_div_mul,show 2^L*V=2^(L-i)*(2^i*V) by rw [←mul_assoc,←pow_add,
      Nat.sub_add_cancel il],Nat.mul_div_cancel_left _ (by positivity : 0<2^(L-i))]

theorem qm_prefix (D : Waterlily d j h m q) (ap : 0<A) (lp : 1≤L)
    (time : v+L≤2*m+3) (scale : A^2*(2^v)^2*q=4*Q*U*2^(m-2))
    (ne : Q≠U) (near : 2^L*(elmDistance Q U)^2<2*(Q+U)) :
    ∃ V t, V+(Q+U)=A*2^h*2^v ∧
      ∀ i≤L, (d-1)/2^(t+(L-i))=2^i*V/A := by
  obtain ⟨V,val,cut⟩ := qm_read D ap lp time scale ne near
  exact ⟨V,j-h-(v+L),val,fun _ il => qm_shift cut il⟩

#print axioms qm_shift
#print axioms qm_prefix

end FiveSeedForest
