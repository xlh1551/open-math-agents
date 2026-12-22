import SalviaWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W Z ε : ℕ}

theorem salvia_borrow (small : ε≤1) (md : W+Y+ε ≡ Z [MOD 2^(v+12)]) :
    ∃ b≤1, W/2^v+Y/2^v+b ≡ Z/2^v [MOD 4096] := by
  have p : 0<2^v := by positivity
  have drop (n : ℕ) : n%2^(v+12)/2^v=n/2^v%4096 := by
    rw [pow_add,Nat.mod_mul,Nat.add_mul_div_left _ _ p,
      Nat.div_eq_of_lt (Nat.mod_lt _ p),zero_add]
    rfl
  have eq := congrArg (fun n => n/2^v) (show (W+Y+ε)%2^(v+12)=Z%2^(v+12) from md)
  rw [drop,drop] at eq
  let b := (W%2^v+Y%2^v+ε)/2^v
  have bound : b<2 := by
    apply (Nat.div_lt_iff_lt_mul p).mpr
    have := Nat.mod_lt W p
    have := Nat.mod_lt Y p
    omega
  refine ⟨b,by omega,?_⟩
  have decomp : (W+Y+ε)/2^v=W/2^v+Y/2^v+b := by
    have split : W+Y+ε=W%2^v+Y%2^v+ε+2^v*(W/2^v+Y/2^v) := by
      rw [mul_add]
      have := Nat.mod_add_div W (2^v)
      have := Nat.mod_add_div Y (2^v)
      omega
    rw [split,Nat.add_mul_div_left _ _ p,add_comm]
  rw [decomp] at eq
  exact eq

#print axioms salvia_borrow

end FiveSeedForest
