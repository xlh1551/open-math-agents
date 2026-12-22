import QuinoaSigned

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem quinoa_size (H : GingerRecord e d j h u g m q k) (ep : e.Prime) (res : e%6=1)
    (pos : 1≤w) (wv : w≤(u+3)/2) (low : e%2^w≤2^L) :
    ∃ Q : ℕ, 1<Q ∧ Q<2^(u-Nat.log 2 e+L+1) ∧ 2^w∣Q*d+1 := by
  have wu : w≤u := by have := H.far;omega
  have inv := (iris_inverse H.witness.lower).of_dvd (pow_dvd_pow 2 wu)
  have md := quinoa_signed H.witness.eq wu wv
  have high : 6≤e%2^w*k := by
    have nonzero : 0<e%2^w := by
      by_contra! bad
      have hit := (pow_dvd_pow 2 pos).trans (Nat.dvd_of_mod_eq_zero (by omega : e%2^w=0))
      omega
    exact (quinoa_k H.witness ep res).trans (Nat.le_mul_of_pos_left _ nonzero)
  refine ⟨e%2^w*k-3,by omega,?_,quinoa_negative inv md (by omega)⟩
  have b := xenon_limit (a:=u-Nat.log 2 e) H.witness ep.pos (by omega)
  have ku : k≤2^(u-Nat.log 2 e+1) := by rw [pow_succ];omega
  have fit := Nat.mul_le_mul low ku
  rw [←pow_add,show L+(u-Nat.log 2 e+1)=u-Nat.log 2 e+L+1 by omega] at fit
  omega

#print axioms quinoa_size

end FiveSeedForest
