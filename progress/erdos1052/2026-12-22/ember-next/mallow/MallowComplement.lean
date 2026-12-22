import MallowLength

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mallow_complement (iy : Ivy Y) (oh : h%4=1) (ow : w%2=1)
    (np : 5≤n) (lo : 2^(n-1)<z) (hi : z<2^n) (room : 2*n≤w+1)
    (sum : Y+z+2*2^w=2*2^h*2^w) :
    6≤n ∧ n%2=0 ∧ (2^n-z)%15=0 ∧ Lilac (2^n-z) n := by
  let p := w+1-n
  let x := 2^n-z
  let a := 2^p*(2^h-1)
  have hp : 2≤2^h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤h)
  have pp : 0<p := by unfold p;omega
  have ap : 0<a := Nat.mul_pos (by positivity) (by omega)
  have id : 2^n*2^p=2*2^w := by
    unfold p
    rw [←pow_add,Nat.add_sub_of_le (by omega),pow_succ']
  have total : 2^n*a=Y+z := by
    unfold a
    rw [←mul_assoc,id]
    have aux : 2*2^w*((2^h-1)+1)=2*2^h*2^w := by
      rw [Nat.sub_add_cancel (by omega)];ring
    rw [mul_add,mul_one] at aux
    omega
  have eq : Y=2^n*(a-1)+x := by
    have := Nat.le_mul_of_pos_right (2^n) ap
    rw [Nat.mul_sub,mul_one]
    unfold x
    omega
  have pow : 2^n=2^(n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have cut : Y/2^(n-1)+2=2^(p+1)*(2^h-1) := by
    rw [eq,pow,mul_assoc,add_comm (2^(n-1)*(2*(a-1))) x,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (by unfold x;omega : x<2^(n-1)),pow_succ',mul_assoc 2 (2^p)]
    change 0+2*(a-1)+2=2*a
    omega
  have he := dvd_pow_self 2 (show h≠0 by omega)
  have odd : Odd (2^h-1) := Nat.odd_iff.mpr (by omega)
  obtain ⟨b,hb⟩ := odd
  rw [hb] at cut
  have pr := lantana_run iy cut
  have en : n%2=0 := by unfold p at pr;omega
  have am : a%15=1 := by
    have ph : 2^p%15=1 := by rw [nerine_cycle,pr];rfl
    have hh : 2^h%15=2 := by rw [nerine_cycle,oh];rfl
    unfold a
    rw [Nat.mul_mod,ph,one_mul];omega
  have dv := Nat.dvd_of_mod_eq_zero (by omega : (a-1)%15=0)
  have high : 15*2^n ∣ 2^n*(a-1) := by rw [mul_comm 15];exact Nat.mul_dvd_mul_left _ dv
  have low := nerine_fifteen iy
  have av : 15 ∣ 2^n*(a-1) := dvd_mul_of_dvd_right dv _
  have xm : x%15=0 := by omega
  exact ⟨by omega,en,xm,lilac_window (t:=0) iy (by simpa only [pow_zero,Nat.div_one] using eq) high⟩

#print axioms mallow_complement

end FiveSeedForest
