import GardeniaRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_end {x y z : ℤ} (H : RoseState u q w x y) (wu : w≤u)
    (oq : Odd q) (id : (q:ℤ)*x-y=(2:ℤ)^w*z)
    (lx : x.natAbs*2^i<2^b) (lz : z.natAbs*2^(i+w)<2^(b+k)) :
    i<b ∧ i+w<b+k ∧ min w (u-w)<(b-i)+(b+k-(i+w)) := by
  obtain ⟨ia,xa⟩ := rose_shrink H.left lx
  obtain ⟨ib,zb⟩ := rose_shrink (rose_nonzero H id) lz
  refine ⟨ia,ib,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ?_⟩
  have na := Int.natAbs_add_le 1 (x*z)
  rw [Int.natAbs_one,Int.natAbs_mul] at na
  have low := rose_product H wu id oq
  have upper := Nat.mul_le_mul (show x.natAbs+1≤_ from xa) (show z.natAbs+1≤_ from zb)
  rw [mul_add,add_mul,mul_one,one_mul] at upper
  have pos : 0<x.natAbs := Int.natAbs_pos.mpr (fun eq => H.left (eq.symm ▸ dvd_zero _))
  rw [pow_add]
  omega

theorem gardenia_width {x : ℤ} (H : RoseState u q v x (-1))
    (xp : 0<x) (cap : q<2^k) (lx : x.natAbs<2^b) (strong : 4*2^u<q^2)
    (oq : Odd q) (ep : 0<u) (scale : V=u+4*v)
    (kg : 2*k=u+g) (bg : 4*b+u=2*v+g) :
    u^2<V*g := by
  let n := v/u
  let w := v%u
  have wle : w<u := Nat.mod_lt v ep
  have split : v=n*u+w := by
    unfold n w
    rw [mul_comm,add_comm,Nat.mod_add_div]
  obtain ⟨X,Y,S,ls,rev,start,xpos,ypos,cone⟩ := gardenia_run H xp cap strong lx ep (show n*u≤v by omega)
  rw [show v-n*u=w by omega] at S
  have dv := rose_div S
  rw [min_eq_left wle.le] at dv
  obtain ⟨Z,id⟩ := dv
  have sz := (gardenia_step xpos ypos cone cap strong wle.le id ls).2.2
  obtain ⟨one,two,lo⟩ := gardenia_end S wle.le oq id ls sz
  have xa := (rose_shrink S.left ls).2
  have zb := (rose_shrink (rose_nonzero S id) sz).2
  have ng : 2*(n*k)=n*u+n*g := by rw [mul_left_comm,kg,mul_add]
  have sc : V=(4*n+1)*u+4*w := by rw [scale,split];ring
  exact gardenia_regions S oq rev id xa zb start xpos wle sc
      (Nat.sub_pos_of_lt one) (Nat.sub_pos_of_lt two) lo
      (g:=g) (by rw [add_mul,mul_assoc];omega) (by rw [add_mul,mul_assoc];omega)

#print axioms gardenia_end
#print axioms gardenia_width

end FiveSeedForest
