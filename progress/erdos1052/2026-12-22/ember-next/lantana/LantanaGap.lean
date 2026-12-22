import LantanaRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_div (zp : 0<Z) (lo : z+Z<W*Z) (hi : W*Z≤z+2*Z) :
    z/Z+2=W := by
  have h₁ := Nat.div_mul_le_self z Z
  have h₂ : z<(z/Z+1)*Z := by
    exact (Nat.div_lt_iff_lt_mul zp).mp (by omega)
  rw [add_mul,one_mul] at h₂
  have left : z/Z+1<W := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le Z)
    rw [add_mul,one_mul]
    omega
  have right : W<z/Z+3 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le Z)
    rw [add_mul]
    omega
  omega

theorem lantana_gap (legal : Ivy (d-1)) (dp : 0<d) (sum : d+D=2^j)
    (room : a<j) (start : 1≤v) (stop : v≤b) (endbit : b≤a)
    (lo : 2*2^a+2^(a-b)≤D+2^(a+1-v))
    (hi : D+2^(a+1-v)<2*2^a+2*2^(a-b)) : (b-v)%4=0 := by
  let Y := 2^(a+1-v)
  let Z := 2^(a-b)
  let W := 2^(b-v+1)
  have lt := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤j by omega)
  rw [pow_succ'] at lt
  have yz : W*Z=Y := by
    unfold W Z Y
    rw [←pow_add,show b-v+1+(a-b)=a+1-v by omega]
  have dvd : 2*Y∣2^j-2*2^a := by
    unfold Y
    rw [←pow_succ',←pow_succ']
    exact Nat.dvd_sub (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 2 (by omega))
  obtain ⟨y,eq⟩ := dvd
  have rel : W*(2*y+1)*Z=2^j-2*2^a+Y := by rw [eq,←yz];ring
  change 2*2^a+Z≤D+Y at lo
  change D+Y<2*2^a+2*Z at hi
  exact lantana_run (i:=a-b) (l:=b-v) (y:=y) legal
    (lantana_div (Z:=Z) (W:=W*(2*y+1)) (by unfold Z;positivity) (by omega) (by omega))

#print axioms lantana_div
#print axioms lantana_gap

end FiveSeedForest
