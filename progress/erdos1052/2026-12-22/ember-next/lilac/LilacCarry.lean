import LilacWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lilac_carry (hp : 0<s) (hit : x+y+E=s*M) (lo : 5*s<E) (hi : E≤8*s) :
    x/s+y/s+6≤M ∧ M≤x/s+y/s+9 := by
  have a := Nat.mod_add_div x s
  have b := Nat.mod_add_div y s
  have xl := Nat.mod_lt x hp
  have yl := Nat.mod_lt y hp
  have l : x/s+y/s+5<M := by
    apply Nat.lt_of_mul_lt_mul_left (a:=s)
    rw [mul_add,mul_add]
    omega
  have r : M<x/s+y/s+10 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=s)
    rw [mul_add,mul_add]
    omega
  omega

theorem lilac_conflict (hx : Lilac x n) (hy : Lilac y n) (le : i+4≤n)
    (hit : x+y+E=2^i*M) (lo : 5*2^i<E) (hi : E≤8*2^i) (md : M%240=80) :
    False := by
  obtain ⟨l,r⟩ := lilac_carry (by positivity) hit lo hi
  have bad := lilac_pair _ (hx.crop i le) _ (hy.crop i le)
  have eq := Nat.add_mod (x/2^i) (y/2^i) 240
  omega

theorem lilac_exit (hx : Lilac x n) (hy : Lilac y n)
    (sum : x+y+E=2^(2*r)*2^b+2^b) (rr : r%4=1) (ar : a%4=0)
    (ap : 4≤a) (eq : b=a+i+2) (le : i+4≤n)
    (lo : 5*2^i<E) (hi : E≤8*2^i) : False := by
  let M := (2^(2*r)+1)*2^(a+2)
  have md : M%240=80 := by
    have h : 2^(2*r)%15=4 := by rw [nerine_cycle,show 2*r%4=2 by omega];rfl
    have g : 2^(a+2)%15=4 := by rw [nerine_cycle,show (a+2)%4=2 by omega];rfl
    have e : M%15=5 := by unfold M;rw [Nat.mul_mod,Nat.add_mod,h,g]
    have d : 16∣M := dvd_mul_of_dvd_right
      (pow_dvd_pow 2 (show 4≤a+2 by omega)) _
    omega
  have id : 2^b=2^i*2^(a+2) := by rw [←pow_add,show b=i+(a+2) by omega]
  apply lilac_conflict hx hy le _ lo hi md
  rw [sum,id];unfold M;ring

#print axioms lilac_carry
#print axioms lilac_conflict
#print axioms lilac_exit

end FiveSeedForest
