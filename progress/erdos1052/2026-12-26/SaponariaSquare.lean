import RuelliaUniform

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spn_round (lb : 4*B+2*r≤p) (ub : p+1≤4*B+2*(r+1))
    (small : (r+1)^2≤4*B) (lo : p^2<16*B*(n+1)) (hi : 16*B*n<(p+1)^2) :
    n=B+r ∨ n=B+r+1 := by
  have down : B+r<n+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=16*B)
    apply lt_of_le_of_lt _ lo
    exact le_trans (show 16*B*(B+r)≤(4*B+2*r)^2 by nlinarith only [Nat.zero_le (r^2)])
      (Nat.pow_le_pow_left lb 2)
  have up : n<B+r+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=16*B)
    apply lt_of_lt_of_le hi
    apply le_trans (Nat.pow_le_pow_left ub 2)
    nlinarith only [small]
  omega

theorem spn_above (head : D/2^(l-a)=2^a) (ak : a≤k) (kl : k≤l) :
    ∃ r, D/2^(l-k)=2^k+r ∧ r<2^(k-a) := by
  induction k,ak using Nat.le_induction with
  | base => exact ⟨0,by simpa using head,by simp⟩
  | succ k ak ih =>
    obtain ⟨r,eq,lt⟩ := ih (by omega)
    obtain ⟨b,bb,bit⟩ := jsn_child (y:=D) kl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
    rw [show k+1-a=k-a+1 by omega,pow_succ',pow_succ' 2 (k-a)]
    exact ⟨2*r+b,by omega,by omega⟩

#print axioms spn_round
#print axioms spn_above

end FiveSeedForest
