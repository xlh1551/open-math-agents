import ResedaTerminal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Q : ℕ}

theorem rd_bound {x : ℤ} (H : RoseState u q v x (-1))
    (xp : 0<x) (cap : q<2^k) (lx : x.natAbs<2^b) (strong : 4*2^u<q^2)
    (oq : Odd q) (ep : 0<u)
    (legal : Ivy (d-1)) (dp : 0<d) (inv : q*d ≡ 1 [MOD 2^u])
    (kg : 2*k=u+g) (bg : 4*b+u=2*v+g) (gp : 3≤g)
    (weight : MuWeight P Q q k g) (qp : 0<Q) (saving : 2^r*Q^(v/u-1)≤P^(v/u-1)) :
    ∃m A C a b T,RdTerminal d u g q (v/u+1) (v%u) r m A C a b T := by
  let n := v/u
  let w := v%u
  have wle : w<u := Nat.mod_lt v ep
  have form : v=n*u+w := by
    unfold n w
    rw [mul_comm,add_comm,Nat.mod_add_div]
  obtain ⟨X,Y,S,_,wt,_,rev,xpos,ypos,cone⟩ := rd_run H xp cap strong lx ep kg weight qp
    (show n*u≤v by omega)
  have ls := mu_cancel wt saving qp
  rw [show v-n*u=w by omega] at S
  have dv := rose_div S
  rw [min_eq_left wle.le] at dv
  obtain ⟨Z,id⟩ := dv
  obtain ⟨zp,_,sz⟩ := gardenia_step xpos ypos cone cap strong wle.le id ls
  obtain ⟨one,two,_⟩ := gardenia_end S wle.le oq id ls sz
  have xa := (rose_shrink S.left ls).2
  have zb := (rose_shrink (rose_nonzero S id) sz).2
  have ng : 2*(n*k)=n*u+n*g := by rw [mul_left_comm,kg,mul_add]
  exact rd_terminal S oq legal dp inv id xpos zp xa zb wle
    (Nat.sub_pos_of_lt one) (Nat.sub_pos_of_lt two) (n:=n) (g:=g)
    (by rw [add_mul,mul_assoc];omega) (by rw [add_mul,mul_assoc];omega)
    rev (rd_saved (rd_weight weight strong kg gp) qp gp saving)

theorem rd_sweet (H₀ : Sweetpea e d j h u g k q) (odd : Odd e)
    (near : (2^j-d)*2^h≤2*2^j)
    (weight : MuWeight P Q q k g) (qp : 0<Q) (saving : 2^r*Q^(j/u-1)≤P^(j/u-1)) :
    ∃m A C a b T,RdTerminal d u g q (j/u+1) (j%u) r m A C a b T := by
  have H := H₀.lower
  have lt := H.below
  have hj := H.ha
  have up : 0<u := H₀.odd.pos
  have eq : 2^u*elmDistance d (2^j)^2+1=d*q := by
    rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega]
    exact H.first
  have strong := (fern_positive H₀.legal H.big odd H.dvd H.split eq).2
  have big : 1<q := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad 2
    have : 0<2^u := by positivity
    omega
  have tight := fern_strict H.high hj lt H₀.eight near
  obtain ⟨x,xp,S,ab⟩ := gardenia_initial big lt eq
  rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega] at ab
  have bg : 4*(j-h+1)+u=2*j+g := by have := H₀.grade;have := H.split;omega
  exact rd_bound S xp H₀.upper (ab.trans_lt tight) strong (acacia_odd eq up) up
    H₀.legal (by have := H.big;omega) (iris_inverse H) H₀.scale bg H₀.gap weight qp saving

theorem rd_data (bad : PoppyBad e d) (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (weight : MuWeight P Q q k g) (qp : 0<Q)
    (saving : 2^r*Q^(bayWidth d/u-1)≤P^(bayWidth d/u-1)) :
    ∃m A C a b T,RdTerminal d u g q (bayWidth d/u+1) (bayWidth d%u) r m A C a b T := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have res := D.residue
  exact rd_sweet H (Nat.odd_iff.mpr (by omega)) (lantana_near D free fail) weight qp saving

#print axioms rd_bound
#print axioms rd_sweet
#print axioms rd_data

end FiveSeedForest
