import IrisRegions

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_general_width {x : ℤ} (H : RoseState u q v x (-1))
    (xp : 0<x) (cap : q<2^k) (lx : x.natAbs<2^b) (strong : 4*2^u<q^2)
    (oq : Odd q) (ep : 0<u) (split : e=2*v+u)
    (legal : Ivy (d-1)) (dp : 0<d) (inv : q*d ≡ 1 [MOD 2^u]) (gp : 3≤g)
    (kg : 2*k=u+g) (bg : 4*b+u=2*v+g) :
    2*u^2<(3*e+u)*g := by
  let n := v/u
  let w := v%u
  have wle : w<u := Nat.mod_lt v ep
  have form : v=n*u+w := by
    unfold n w
    rw [mul_comm,add_comm,Nat.mod_add_div]
  obtain ⟨X,Y,S,ls,_,_,xpos,ypos,cone⟩ := gardenia_run H xp cap strong lx ep (show n*u≤v by omega)
  rw [show v-n*u=w by omega] at S
  have dv := rose_div S
  rw [min_eq_left wle.le] at dv
  obtain ⟨Z,id⟩ := dv
  obtain ⟨zp,_,sz⟩ := gardenia_step xpos ypos cone cap strong wle.le id ls
  obtain ⟨one,two,_⟩ := gardenia_end S wle.le oq id ls sz
  have xa := (rose_shrink S.left ls).2
  have zb := (rose_shrink (rose_nonzero S id) sz).2
  have ng : 2*(n*k)=n*u+n*g := by rw [mul_left_comm,kg,mul_add]
  have main := iris_regions S oq legal dp inv id xpos zp xa zb wle
    (Nat.sub_pos_of_lt one) (Nat.sub_pos_of_lt two) gp (n:=n)
    (by rw [add_mul,mul_assoc];omega) (by rw [add_mul,mul_assoc];omega)
  have eq : 3*e+u=2*((3*n+2)*u+3*w) := by rw [split,form];ring
  rw [eq,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left main (by decide)

#print axioms iris_general_width

end FiveSeedForest
