import IxoraCheck

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ixora_zero (legal : Ivy z) (ev : z/2^i%2=0) : Ivy (z/2^i) := by
  induction legal generalizing i with
  | zero => rw [Nat.zero_div];exact Ivy.zero
  | @even z L ih =>
    cases i with
    | zero => rw [pow_zero,Nat.div_one];exact Ivy.even L
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,show 2*z/2=z by omega] at ev ⊢
      exact ih ev
  | @ones z L ih =>
    by_cases sm : i<4
    · interval_cases i <;> norm_num at ev <;> omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt sm)
    rw [pow_add,←Nat.div_div_eq_div_mul,show (16*z+15)/2^4=z by omega] at ev ⊢
    exact ih ev

theorem ixora_pair (legal : Ivy Y) (oy : Y%2=1) (cut : T=Y/2^i)
    (room : 244≤ i) (odd : x%2=1) (small : x≤15)
    (hit : Y^2+2^x ≡ T+1 [MOD 2^i]) : False := by
  have mod := hit.of_dvd (pow_dvd_pow 2 (by omega : 1≤ i))
  change (Y^2+2^x)%2=(T+1)%2 at mod
  have := dvd_pow_self 2 (by omega : x≠0)
  have : Y^2%2=1 := by rw [sq,Nat.mul_mod,oy]
  have ev : T%2=0 := by omega
  have word : Ivy T := by rw [cut] at ev ⊢;exact ixora_zero legal ev
  have ok := ixora_table ⟨x/2,by omega⟩
  change ixoraTest (2^(2*(x/2)+1)) 60 15 16 0 2=true at ok
  rw [show 2*(x/2)+1=x by omega] at ok
  rcases yucca_split legal with ⟨z,eq,_⟩|⟨z,eq,L⟩
  · omega
  exact ixora_check ok (hit.of_dvd (pow_dvd_pow 2 room)) L (yucca_even word ev)
    (by omega) (by omega)

#print axioms ixora_zero
#print axioms ixora_pair

end FiveSeedForest
