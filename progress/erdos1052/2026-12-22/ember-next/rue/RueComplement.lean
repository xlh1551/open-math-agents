import RueTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem rue_complement (bp : 0<B) (eq : z+F+1=A*B)
    (lo : N*B≤F) (hi : F<(N+1)*B) : z/B+N+1=A := by
  have dl := Nat.div_mul_le_self z B
  have dh := (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self (z/B))
  rw [Nat.succ_mul] at dh hi
  apply Nat.le_antisymm
  · by_contra! bad
    have h := Nat.mul_le_mul_right B (show A≤z/B+N by omega)
    rw [add_mul] at h
    omega
  by_contra! bad
  have h := Nat.mul_le_mul_right B (show z/B+N+2≤A by omega)
  rw [add_mul,add_mul] at h
  omega

theorem rue_exclude (legal : Ivy z) (eq : z+F+1=2^(r+T)*P) (size : 10≤T)
    (lo : N*2^(T-10)≤F) (hi : F<(N+1)*2^(T-10))
    (small : N<1024) (no : 1023-N∉ivyWords 10) : False := by
  have dec : 2^(r+T)*P=2^r*P*1024*2^(T-10) := by
    rw [pow_add,show (1024:ℕ)=2^10 by decide,mul_assoc (2^r*P),←pow_add 2 10,
      Nat.add_sub_of_le size]
    ring
  rw [dec] at eq
  have aux := rue_complement (by positivity) eq lo hi
  have step := ivy_words legal 10 (T-10)
  rw [show (2:ℕ)^10=1024 by decide,show z/2^(T-10)%1024=1023-N by omega] at step
  exact no step

#print axioms rue_complement
#print axioms rue_exclude

end FiveSeedForest
