import IrisCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_width {x : ℤ} (S : RoseState u q j x (-1)) (xp : 0<x)
    (legal : Ivy (d-1)) (dp : 0<d) (oq : Odd q)
    (inv : q*d ≡ 1 [MOD 2^u]) (low : 9*2^u≤2*q^2) (cap : 4*q^2≤25*2^u)
    (up : 0<u) (uj : u≤j) (split : e=2*j+u) :
    u^2+6*(j%u)≤3*e+9*u := by
  let n := j/u
  let w := j%u
  have wu : w<u := Nat.mod_lt j up
  have form : j=n*u+w := by
    unfold n w
    rw [mul_comm,add_comm,Nat.mod_add_div]
  have np : 0<n := Nat.div_pos uj up
  have qp : 0<(q:ℤ) := by
    by_contra! no
    rw [show q=0 by omega] at low
    have : 0<2^u := by positivity
    omega
  have lo : 9*(2:ℤ)^u≤2*(q:ℤ)^2 := by exact_mod_cast low
  have hi : 4*(q:ℤ)^2≤25*2^u := by exact_mod_cast cap
  obtain ⟨X,Y,H,_,px,py,c,le⟩ := iris_run S xp qp lo hi up (show n*u≤j by omega)
  rw [show j-n*u=w by omega] at H le
  have div := rose_div H
  rw [min_eq_left wu.le] at div
  obtain ⟨Z,step⟩ := div
  obtain ⟨pz,endbd⟩ := iris_end qp lo hi px py c step le np
  have size : 1+X.natAbs*Z.natAbs≤10*4^n := by
    rw [←abs_of_pos px,←abs_of_pos pz,←Int.natCast_natAbs,←Int.natCast_natAbs] at endbd
    exact_mod_cast endbd
  apply iris_distance form split
  obtain ⟨t,⟨_,T⟩|⟨_,T⟩⟩ := iris_terminal H wu.le oq step px pz
  · exact iris_count T legal dp oq inv cap size np
  rw [mul_comm X.natAbs] at size
  exact iris_count T legal dp oq inv cap size np

#print axioms iris_width

end FiveSeedForest
