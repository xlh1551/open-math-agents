import FernBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z : ℤ}

theorem fern_run (H : RoseState u q a x (-1)) (disc : (q:ℤ)^2≤4*2^u)
    (big : 1<q) (up : 0<u) (nv : n*u≤a) :
    ∃X Y : ℤ,RoseState u q (a-n*u) X Y ∧ Y^2≤((n:ℤ)+1)^2*(q*2^(a-n*u)) := by
  induction n with
  | zero =>
    rw [zero_mul,Nat.sub_zero]
    refine ⟨x,-1,H,?_⟩
    have qp : 0<(q:ℤ) := by omega
    have pos : 0<(q:ℤ)*2^a := by positivity
    norm_num
    omega
  | succ n ih =>
    rw [Nat.succ_mul] at nv
    obtain ⟨X,Y,S,ls⟩ := ih (by omega)
    have ur : u≤a-n*u := by omega
    have dv := rose_div S
    rw [min_eq_right ur] at dv
    obtain ⟨Z,id⟩ := dv
    rw [Nat.succ_mul,show a-(n*u+u)=a-n*u-u by omega]
    refine ⟨Z,X,rose_step S up ur id,?_⟩
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ)<2^u)
    rw [mul_left_comm (2^u) _ ((q:ℤ)*_),mul_left_comm (2^u) (q:ℤ),←pow_add,
      Nat.add_sub_of_le ur]
    push_cast
    exact fern_state S disc (by positivity) ls

theorem fern_first (H : RoseState u q w x y) (disc : (q:ℤ)^2≤4*2^u)
    (le : y^2≤((n:ℤ)+1)^2*(q*2^w)) (wu : w≤u) :
    (2:ℤ)^(u-w)*x^2≤((n:ℤ)+2)^2*q := by
  have bd := fern_state H disc (by positivity) le
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ)<2^w)
  rw [mul_right_comm (2^(u-w)) (x^2),←pow_add,Nat.sub_add_cancel wu,mul_assoc _ (q:ℤ),
    show (n:ℤ)+2=n+1+1 by ring]
  exact bd

theorem fern_second (H : RoseState u q w x y) (disc : (q:ℤ)^2≤4*2^u)
    (le : (2:ℤ)^(u-w)*x^2≤((n:ℤ)+2)^2*q) (wu : w≤u)
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) :
    (2:ℤ)^w*z^2≤((n:ℤ)+3)^2*q := by
  rw [show (n:ℤ)+3=n+2+1 by ring]
  refine fern_norm (q:=q) ?_ ?_ (by positivity) (by positivity) le
  · rw [mul_assoc,←pow_add,Nat.add_sub_of_le wu]
    exact disc
  linear_combination rose_terminal H wu id

#print axioms fern_run
#print axioms fern_first
#print axioms fern_second

end FiveSeedForest
