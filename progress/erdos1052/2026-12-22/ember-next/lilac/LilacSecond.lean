import LilacBracket

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem lilac_approx (cp : 0<c) (wp : 0<W) (np : 0<N)
    (val : q=W+z) (zp : 0<z) (zn : z<N) (sm : z^2≤W)
    (nc : N*c=2*W) (rr : R=2*W*c) (us : U=4*W*c^2*q)
    (ns : ∀ a : ℕ, a^2≠U) :
    ∃ a T, a+1+T=c*(2*W+z) ∧ a^2*W<R^2*q ∧ R^2*q<(a+1)^2*W ∧
      4*N*T<2*z^2 ∧ 2*z^2<4*N*T+5*N := by
  let M := c*(2*W+z)
  have diff : M^2=U+c^2*z^2 := by unfold M;rw [us,val];ring
  have hi : U<M^2 := by rw [diff];exact Nat.lt_add_of_pos_right (by positivity)
  have lo : R^2<U := by
    rw [us,val,mul_add,rr]
    nlinarith only [show 0<4*W*c^2*z by positivity]
  obtain ⟨a,T,ra,eq,low,high,l,r⟩ := lilac_bracket ns lo hi diff
  have wu : R^2*q=U*W := by rw [rr,us];ring
  refine ⟨a,T,eq,?_,?_,lilac_ratio cp np nc sm zn rfl (rr ▸ ra) eq l r⟩
  · rw [wu];exact Nat.mul_lt_mul_of_pos_right low wp
  rw [wu];exact Nat.mul_lt_mul_of_pos_right high wp

theorem lilac_second (H : Waterlily d j h m q) (wm : w=m-2) (_np : 6≤n)
    (room : 2*n≤w+1) (ow : w%2=1) (oq : q%2=1)
    (val : q=2^w+z) (zp : 0<z) (zn : z<2^n) (sm : z^2≤2^w)
    (iy : Ivy Y) (sum : Y+z+2*2^w=2*2^h*2^w) :
    ∃ T, Lilac T n ∧ 4*2^n*T<2*z^2 ∧ 2*z^2<4*2^n*T+5*2^n := by
  let p := w+1-n
  let v := w+1+p
  let c := 2^p
  let U := 4*2^w*c^2*q
  have pn : n≤p := by unfold p;omega
  have nc : 2^n*c=2*2^w := by
    unfold c p
    rw [←pow_add,Nat.add_sub_of_le (by omega),pow_succ']
  have rr : 2^v=2*2^w*c := by unfold v c;rw [pow_add,pow_succ' 2 w]
  have ueq : U=2^(2+w+p*2)*q := by
    unfold U c
    rw [pow_add,pow_add,pow_mul]
    rfl
  have ns := lilac_nonsquare (by omega : (2+w+p*2)%2=1) oq ueq
  obtain ⟨a,T,eq,lo,hi,left,right⟩ := lilac_approx (by unfold c;positivity)
    (by positivity) (by positivity) val zp zn sm nc rr (show U=4*2^w*c^2*q from rfl) ns
  rw [wm] at lo hi
  have read := H.read v a (by unfold v p;omega) lo hi
  have ceq : c*Y+c*(2*2^w+z)=2^h*2^v := by
    rw [←mul_add,show Y+(2*2^w+z)=2*2^h*2^w by omega,rr];ring
  have cut : (d-1)/2^(j-h-v)=c*Y+T := by omega
  have dv : 15*2^n∣c*Y := by
    rw [mul_comm c Y]
    exact mul_dvd_mul (Nat.dvd_of_mod_eq_zero (nerine_fifteen iy)) (pow_dvd_pow 2 pn)
  exact ⟨T,lilac_window H.legal cut dv,left,right⟩

#print axioms lilac_approx
#print axioms lilac_second

end FiveSeedForest
