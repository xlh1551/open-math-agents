import IxoraSplit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ixora_linear (main : 2^u*d^2+1 ≡ d*q [MOD 2^j])
    (dm : d ≡ 1 [MOD 2^i]) (room : l≤j) (le : l≤u+i) :
    d*q ≡ 1+2^u [MOD 2^l] := by
  have eq := (dm.pow 2).mul_left' (2^u)
  rw [←pow_add,one_pow,mul_one] at eq
  rw [add_comm 1]
  exact (main.symm.of_dvd (pow_dvd_pow 2 room)).trans
    ((eq.of_dvd (pow_dvd_pow 2 le)).add_right 1)

theorem ixora_low (legal : Ivy Y) (val : d=1+2^i*Y) (qv : q=1+2^i*z)
    (oz : z%2=1) (zn : z<2^i) (dm : d ≡ 1 [MOD 2^i])
    (main : 2^u*d^2+1 ≡ d*q [MOD 2^j]) (room : 3*u≤j)
    (far : 244≤ i) (odd : u%2=1) (lo : 2*i<u) (hi : u≤2*i+15) : False := by
  let x := u-2*i
  have linear := ixora_linear main dm (by omega : i+(i+i)≤j) (by omega)
  have eq : 2^u=2^i*2^i*2^x := by rw [←pow_add,←pow_add,show i+i+x=u by unfold x;omega]
  rw [val,qv,eq,pow_add,pow_add] at linear
  have pair := ixora_split (by positivity) (by omega) zn linear
  have oy : Y%2=1 := by
    have step : Y+z+2^i*(Y*z) ≡ 2^i*2^x [MOD 2^i*2^i] := by
      apply Nat.ModEq.mul_left_cancel' (by positivity : 2^i≠0)
      apply Nat.ModEq.add_left_cancel' 1
      convert linear using 1 <;> ring
    have ev := dvd_pow_self 2 (by omega : i≠0)
    have mod := step.of_dvd (dvd_mul_of_dvd_left ev _)
    have := dvd_mul_of_dvd_left ev (Y*z)
    have := dvd_mul_of_dvd_left ev (2^x)
    unfold Nat.ModEq at mod
    omega
  exact ixora_pair legal oy rfl far (by unfold x;omega) (by unfold x;omega) pair

#print axioms ixora_linear
#print axioms ixora_low

end FiveSeedForest
