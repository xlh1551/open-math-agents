import ThymeRegion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thyme_width {x : ℤ} (H : RoseState u q v x (-1))
    (cap : q<2^k) (uk : u≤2*k) (lx : x.natAbs<2^b) (sqbd : 2^u≤q^2) (fit : 1+k+v≤u+2*b)
    (oq : Odd q) (ep : 0<u) (scale : V=u+4*v)
    (kg : 2*k=u+g) (bg : 4*b+u=2*v+g+2) :
    u^2<V*g ∨ u=3*v ∧ x= -1 := by
  let n := v/u
  let w := v%u
  have wle : w<u := Nat.mod_lt v ep
  have split : v=n*u+w := by
    unfold n w
    rw [mul_comm,add_comm,Nat.mod_add_div]
  obtain ⟨X,Y,S,ls,rev,start⟩ := thyme_run H cap sqbd uk fit lx ep (show n*u≤v by omega)
  rw [show v-n*u=w by omega] at S
  have endfit := rose_fit fit uk n (by omega)
  rw [show v-n*u=w by omega] at endfit
  obtain ⟨one,two,lo⟩ := rose_end S wle.le oq cap ls sqbd endfit
  have dv := rose_div S
  rw [min_eq_left wle.le] at dv
  obtain ⟨Z,id⟩ := dv
  have xa := (rose_shrink S.left ls).2
  have zb := (rose_shrink (rose_nonzero S id) (rose_size S id cap sqbd endfit ls)).2
  have ng : 2*(n*k)=n*u+n*g := by rw [mul_left_comm,kg,mul_add]
  have sc : V=(4*n+1)*u+4*w := by rw [scale,split];ring
  rcases thyme_regions S oq rev id xa zb (fun eq => (start eq).2) wle sc
      (Nat.sub_pos_of_lt one) (Nat.sub_pos_of_lt two) lo
      (g:=g) (by rw [add_mul,mul_assoc];omega) (by rw [add_mul,mul_assoc];omega)
    with good|⟨zero,he,neg⟩
  · exact Or.inl good
  rw [zero,zero_mul,zero_add] at split
  exact Or.inr ⟨by omega,(start zero).1.symm.trans neg⟩

#print axioms thyme_width

end FiveSeedForest
