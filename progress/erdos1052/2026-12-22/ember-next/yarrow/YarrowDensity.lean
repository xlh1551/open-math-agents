import YarrowBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yarrow_product (a b : ℕ) : xyrisBits (a*b)≤xyrisBits a*xyrisBits b := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases z : a=0
    · simp [z,xyris_zero]
    have step := ih (a/2) (by omega)
    rcases (show a=2*(a/2) ∨ a=2*(a/2)+1 by omega) with ev|od
    · rw [ev,mul_assoc,xyris_even,xyris_even];exact step
    rw [od,xyris_odd,add_mul,one_mul,add_mul,one_mul,mul_assoc]
    apply (xyris_add _ _).trans
    rw [xyris_even]
    exact Nat.add_le_add_right step _

theorem yarrow_front (H : PeonyLower e d j h u q)
    (cut : YarrowCut j (2^j-d) v k n a b T C) :
    2*b≤k*(k+1)+2*k*xyrisBits q := by
  obtain ⟨r,hr⟩ := (yarrow_div H cut).1
  have rp : 0<r := by
    by_contra! no
    rw [show r=0 by omega,mul_zero] at hr
    unfold yarrowLow at hr
    omega
  have lo := xyris_ones rp b
  unfold yarrowLow at hr
  rw [mul_comm,←hr,Nat.add_sub_cancel] at lo
  have hi := xyris_add (2^u*T^2) (q*T)
  rw [xyris_pow] at hi
  have sq := (xyris_square T).trans (Nat.mul_le_mul cut.front (Nat.add_le_add_right cut.front 1))
  have pr := (yarrow_product q T).trans (Nat.mul_le_mul_left _ cut.front)
  nlinarith only [sq,pr,hi,lo]

theorem yarrow_back (H : PeonyLower e d j h u q)
    (cut : YarrowCut j (2^j-d) v k n a b T C)
    (near : (2^j-d)*2^h≤2*2^j) (small : 2*q≤2^u) :
    2*h≤n*(n+1)+2*(u+a+3) := by
  have pos : 0<T := lt_of_lt_of_le (by positivity) cut.base
  have main := yarrow_split H cut.val
  have high := yarrow_rest cut.val pos cut.cap small (yarrow_limit H near)
  have rest : 0<yarrowRest u b C q T := by unfold yarrowRest yarrowLow;omega
  have qp : 0<q := by by_contra! no;rw [show q=0 by omega,zero_mul] at main;unfold yarrowRest yarrowLow at main;omega
  have lo := xyris_ones qp j
  rw [←main,Nat.add_sub_assoc rest] at lo
  have hi := xyris_add (2^(u+2*b)*C^2) (yarrowRest u b C q T-1)
  rw [xyris_pow] at hi
  have tot := lo.trans hi
  have sq := (xyris_square C).trans (Nat.mul_le_mul cut.back (Nat.add_le_add_right cut.back 1))
  have := xyris_upper (lt_of_le_of_lt (Nat.sub_le _ 1) high)
  have := H.ha
  omega

#print axioms yarrow_product
#print axioms yarrow_front
#print axioms yarrow_back

end FiveSeedForest
