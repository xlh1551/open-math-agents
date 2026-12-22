import OreganoSmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_room (wp : 0<W) (bp : 0<B) (sq : R^2=B*T)
    (mh : 64*W^2≤H) (big : 7≤k) (huge : H^(9*k)<T) : 4*W^2≤R := by
  have hp : 0<H := by
    have : 0<W^2 := by positivity
    omega
  have lt := (Nat.pow_le_pow_right hp (by omega : 2≤9*k)).trans_lt huge
  have fit := Nat.le_mul_of_pos_left T bp
  rw [←sq] at fit
  by_contra! no
  have := Nat.pow_le_pow_left (by omega : R≤H) 2
  omega

theorem oregano_compare (kp : 7≤k) (tp : 0<T) (big : 16≤H)
    (small : (16*N^4)^2≤H) (rad : R^4≤H^2*T^2) (two : (2*W)^4≤H^2) (ap : 0<A) (mul : A≤H)
    (low : T^(4*k-1)≤X^4) (high : X^4≤H^7*T^(4*k-1))
    (eq : V=A^(2*k-1)*X) (size : D≤2*W*H^(2*k)*(N^(k-1)*R*(T+1)^(k-1)))
    (alt : V≤D ∨ (T+1)^k≤V+D) : T≤H^(9*k) := by
  subst V
  by_contra! huge
  have sm := (Nat.pow_le_pow_left size 4).trans (oregano_small tp kp (by omega) small rad two)
  have lo := low.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left X
    (show 0<A^(2*k-1) by positivity)) 4)
  obtain ⟨l,r⟩ := sedge_separate (by omega) huge sm lo (oregano_scaled big kp mul high)
  exact alt.elim l.not_ge r.not_ge

#print axioms oregano_room
#print axioms oregano_compare

end FiveSeedForest
