import FernEnd

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_terminal (up : 0<u) (big : 1<q)
    (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (disc : q^2≤4*2^u) :
    ∃H, 2≤H ∧ H≤2*(a/u+3)^2 ∧ 2^u≤q*H*H ∧ 4*2^u*(H-1)^2≤q^2*H^2 := by
  obtain ⟨x,S,_⟩ := rose_initial big eq
  have di : (q:ℤ)^2≤4*2^u := by exact_mod_cast disc
  obtain ⟨X,Y,T,le⟩ := fern_run S di big up (Nat.div_mul_le_self a u)
  let w := a-a/u*u
  have wu : w≤u := by
    have z := Nat.mod_add_div a u
    rw [mul_comm u] at z
    unfold w
    have := Nat.mod_lt a up
    omega
  have dv := rose_div T
  rw [min_eq_left wu] at dv
  obtain ⟨Z,id⟩ := dv
  obtain ⟨pos,cap,left,right,sqbd⟩ := fern_end T di big wu id le
  let H := (1+X*Z).natAbs
  have val : (H:ℤ)=1+X*Z := by unfold H;rw [Int.natCast_natAbs,abs_of_pos (by omega)]
  rw [←val] at pos cap left right sqbd
  have low : 2≤H := by omega
  have small : 2^min w (u-w)≤H := rose_product T wu id (acacia_odd eq up)
  have large : 2^max w (u-w)≤q*H := by
    rcases le_total w (u-w) with lt|lt
    · rw [max_eq_right lt];exact_mod_cast left
    rw [max_eq_left lt];exact_mod_cast right
  refine ⟨H,low,by exact_mod_cast cap,?_,?_⟩
  · apply le_trans _ (Nat.mul_le_mul large small)
    rw [←pow_add,max_add_min,Nat.add_sub_of_le wu]
  rw [show X*Z=((H-1:ℕ):ℤ) by omega] at sqbd
  exact_mod_cast sqbd

#print axioms fern_terminal

end FiveSeedForest
