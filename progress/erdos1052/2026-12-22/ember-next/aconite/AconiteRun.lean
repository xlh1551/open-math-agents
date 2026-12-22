import AconiteRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aconite_run (iv : Ivy x) (ik : i<n) (lo : 2^i<F) (hi : F≤2*2^i)
    (id : x+F=2^n*(2*b+1)) : (n-i-1)%4=0 := by
  have pw : 2^n=2^i*2^(n-i-1+1) := by rw [←pow_add];congr 1;omega
  have pos : 0<2^i := by positivity
  apply lantana_run iv (i:=i) (y:=b)
  rw [pw,mul_assoc] at id
  have eq := Nat.div_add_mod x (2^i)
  have rem := Nat.mod_lt x pos
  apply Nat.le_antisymm
  · change x/2^i+1<2^(n-i-1+1)*(2*b+1)
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^i))
    rw [mul_add (2^i) (x/2^i),mul_one]
    omega
  have bound : 2^(n-i-1+1)*(2*b+1)<x/2^i+2+1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^i))
    rw [mul_add (2^i) (x/2^i+2),mul_add (2^i) (x/2^i)]
    omega
  omega

theorem aconite_lead (iy : Ivy Y) (kp : 1≤k) (lo : 2^k≤L)
    (id : Y=L+4*2^k*b) : 3*2^k≤2*L := by
  by_contra! sm
  have pw : 2^k=2^(k-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel kp]
  rw [pw] at lo sm id
  have e : L/2^(k-1)=2 := by
    have pos : 0<2^(k-1) := by positivity
    have le : 2≤L/2^(k-1) := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    have lt : L/2^(k-1)<3 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    omega
  have bad : Ivy (Y+1-1) := by simpa using iy
  apply iris_forbidden bad (k-1)
  rw [Nat.add_sub_cancel,id,show 4*(2^(k-1)*2)*b=2^(k-1)*(8*b) by ring,
    Nat.add_mul_div_left _ _ (by positivity),e]
  omega

#print axioms aconite_run
#print axioms aconite_lead

end FiveSeedForest
