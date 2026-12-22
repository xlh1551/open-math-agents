import RoseNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rose_cross (lo : g<u) (hi : u<K*g)
    (cmp : u+K*u+g≤2*e+K*g) : u^2+g^2<2*e*g := by
  have mul := Nat.mul_le_mul_right g cmp
  have strict : g*(K*g-u)<u*(K*g-u) := Nat.mul_lt_mul_of_pos_right lo (Nat.sub_pos_of_lt hi)
  have eq := Nat.sub_add_cancel hi.le
  nlinarith only [strict,mul,congrArg (fun i => i*g) eq,congrArg (fun i => i*u) eq]

theorem rose_intervals (ep : 0<u) (ue : u<e) (ge : g≤e) (wle : w<u) (scale : e=u+2*(n*u+w))
    (one : 0<A) (two : 0<B) (lo : min w (u-w)<A+B)
    (left : 4*A+u=2*w+(2*n+1)*g+2)
    (right : 4*B+2*w=u+(2*n+3)*g+2) :
    u^2+g^2<2*e*g := by
  rw [add_mul,mul_assoc] at left right
  rw [mul_add,mul_comm 2 (n*u)] at scale
  by_cases small : u≤g
  · have gl := Nat.mul_le_mul_left g ge
    have ul := Nat.mul_lt_mul_of_pos_right ue ep
    have el := Nat.mul_le_mul_left e small
    nlinarith only [gl,ul,el]
  by_cases mid : 2*w≤u
  · apply rose_cross (K:=4*n+3) (by omega)
    · rw [add_mul,mul_assoc];omega
    rw [add_mul (4*n) _ u,add_mul (4*n) _ g,mul_assoc 4 n u,mul_assoc 4 n g]
    omega
  apply rose_cross (K:=4*n+5) (by omega)
  · rw [add_mul,mul_assoc];omega
  rw [add_mul (4*n) _ u,add_mul (4*n) _ g,mul_assoc 4 n u,mul_assoc 4 n g]
  omega

theorem rose_numbers (ep : 0<u) (ue : u<e) (ge : g≤e) (wle : w<u) (scale : e=u+2*(n*u+w))
    (one : n*u<b+n*k) (two : n*u+w<b+n*k+k)
    (lo : min w (u-w)<(b+n*k-n*u)+(b+n*k+k-(n*u+w)))
    (kg : 2*k=u+g) (bg : 4*b+u=2*(n*u+w)+g+2) :
    u^2+g^2<2*e*g := by
  have ng : 2*(n*k)=n*u+n*g := by
    rw [mul_left_comm,kg,mul_add]
  apply rose_intervals ep ue ge wle scale (Nat.sub_pos_of_lt one) (Nat.sub_pos_of_lt two) lo
  · rw [add_mul,mul_assoc]
    omega
  rw [add_mul,mul_assoc]
  omega

theorem rose_width {x y : ℤ} (H : RoseState u q v x y)
    (cap : q<2^k) (uk : u≤2*k) (lx : x.natAbs<2^b) (sqbd : 2^u≤q^2) (fit : 1+k+v≤u+2*b)
    (oq : Odd q) (ep : 0<u) (ue : u<e) (ge : g≤e) (scale : e=u+2*v)
    (kg : 2*k=u+g) (bg : 4*b+u=2*v+g+2) :
    u^2+g^2<2*e*g := by
  let n := v/u
  let w := v%u
  have wle : w<u := Nat.mod_lt v ep
  have split : v=n*u+w := by
    unfold n w
    rw [mul_comm,add_comm,Nat.mod_add_div]
  obtain ⟨X,Y,S,ls⟩ := rose_run H cap sqbd uk fit lx ep (show n*u≤v by omega)
  rw [show v-n*u=w by omega] at S
  have endfit := rose_fit fit uk n (by omega)
  rw [show v-n*u=w by omega] at endfit
  obtain ⟨one,two,lo⟩ := rose_end S wle.le oq cap ls sqbd endfit
  rw [split] at scale bg
  exact rose_numbers ep ue ge wle scale one two lo kg bg

#print axioms rose_cross
#print axioms rose_intervals
#print axioms rose_numbers
#print axioms rose_width

end FiveSeedForest
