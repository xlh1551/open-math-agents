import HelleboreTerminal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hb_run {x : ℤ} (H : RoseState u q v x (-1))
    (xp : 0<x) (cap : q<2^k) (lx : x.natAbs<2^b) (strong : 4*2^u<q^2)
    (oq : Odd q) (ep : 0<u)
    (legal : Ivy (d-1)) (dp : 0<d) (inv : q*d ≡ 1 [MOD 2^u])
    (kg : 2*k=u+g) (bg : 4*b+u=2*v+g) :
    ∃ m J A C a b T, HbTerminal u g q (v/u) (v%u) m J A C a b T := by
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
  exact hb_terminal S oq legal dp inv id xpos zp xa zb wle
    (Nat.sub_pos_of_lt one) (Nat.sub_pos_of_lt two) (n:=n) (g:=g)
    (by rw [add_mul,mul_assoc];omega) (by rw [add_mul,mul_assoc];omega)

theorem hb_sweet (P : Sweetpea e d j h u g k q) (odd : Odd e)
    (near : (2^j-d)*2^h≤2*2^j) :
    ∃ m J A C a b T, HbTerminal u g q (j/u) (j%u) m J A C a b T := by
  have H := P.lower
  have lt := H.below
  have hj := H.ha
  have up : 0<u := P.odd.pos
  have eq : 2^u*elmDistance d (2^j)^2+1=d*q := by
    rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega]
    exact H.first
  have strong := (fern_positive P.legal H.big odd H.dvd H.split eq).2
  have big : 1<q := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad 2
    have : 0<2^u := by positivity
    omega
  have tight := fern_strict H.high hj lt P.eight near
  obtain ⟨x,xp,S,ab⟩ := gardenia_initial big lt eq
  rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega] at ab
  have bg : 4*(j-h+1)+u=2*j+g := by have := P.grade;have := H.split;omega
  exact hb_run S xp P.upper (ab.trans_lt tight) strong (acacia_odd eq up) up
    P.legal (by have := H.big;omega) (iris_inverse H) P.scale bg

#print axioms hb_run
#print axioms hb_sweet

end FiveSeedForest
