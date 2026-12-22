import PachiraLength

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qja_power (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) :
    2^(m-2)<(q-2^(m-2))^2 := by
  have sp := H.main.split
  have lt := H.main.lt
  have sc := H.scale
  have grade := H.grade
  have ux := H.ux
  have hp := pansy_bounds bad
  have eq : elmDistance e (2*bayWidth d)=u := by unfold elmDistance;omega
  dsimp only at hp
  rw [if_neg (by omega : ¬2*bayWidth d≤e),eq,
    show (e+u+4-4*bayHeight d)/2=m by omega] at hp
  have first := H.main.first
  rw [←ux] at first
  rw [first,Nat.mul_div_cancel_left _ H.main.big.le] at hp
  exact hp.1

theorem qja_floor (kp : k≤a) (eq : D/2^(a-k)=p) :
    p*2^a≤2^k*D ∧ 2^k*D<(p+1)*2^a := by
  obtain ⟨lo,hi⟩ := nerine_floor D (by positivity : 0<2^(a-k))
  rw [eq] at lo hi
  have se : 2^a=2^k*2^(a-k) := by rw [←pow_add,Nat.add_sub_of_le kp]
  rw [se]
  constructor
  · rw [mul_left_comm p]
    exact Nat.mul_le_mul_left _ lo
  rw [mul_left_comm (p+1)]
  exact Nat.mul_lt_mul_of_pos_left hi (by positivity)

variable {W : ℕ}

theorem qja_error (fp : 4≤F) (large : 128≤W)
    (bound : F*D<(F+1)*X) (upper : (y+W)*X^2<W*D^2+X^2)
    (lower : W<y^2) : F^2<8*W := by
  have scaled : F^2*y<F^2+W*(2*F+1) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (X^2))
    nlinarith only [Nat.mul_lt_mul_of_pos_left upper (by positivity : 0<F^2),
      Nat.mul_le_mul_left W (Nat.pow_le_pow_left bound.le 2)]
  have rough : 4*F*y<4*F+9*W := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le F)
    nlinarith only [scaled,Nat.mul_le_mul_left W fp]
  have big : 8≤y := by
    by_contra! no
    have := Nat.pow_le_pow_left no.le 2
    omega
  have tight : 7*F*y<18*W := by
    nlinarith only [rough,Nat.mul_le_mul_left F big]
  by_contra! no
  have sq := Nat.pow_lt_pow_left tight (by decide : (2:ℕ)≠0)
  nlinarith only [sq,Nat.mul_le_mul no lower.le,Nat.zero_le (W^2)]

theorem qja_scale (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (small : t≤9) (ap : 16≤a) (room : a+1≤bayWidth d-bayHeight d)
    (before : jsnTop d (bayWidth d) (bayHeight d) a=2^a) :
    2*a≤m ∧ 2*a+14≤Nat.log 2 e := by
  have bound := (qja_floor (by omega : a≤bayWidth d-bayHeight d)
    (show (2^bayWidth d-d)/2^(bayWidth d-bayHeight d-a)=2^a from before)).2
  have gap := H.gap
  have mt := (lcd_size H).2
  have large : 128≤2^(m-2) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 7≤m-2)
  have fp : 4≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤a)
  have qw := (lantana_bound H.band).1
  have up := H.band.above
  have hi : (q-2^(m-2)+2^(m-2))*(2^(bayWidth d-bayHeight d))^2 <
      2^(m-2)*(2^bayWidth d-d)^2+(2^(bayWidth d-bayHeight d))^2 := by
    rwa [Nat.sub_add_cancel qw.le]
  have size := qja_error fp large bound hi (qja_power bad H)
  rw [←pow_mul,show 8=(2:ℕ)^3 by decide,←pow_add] at size
  have dep : 2*a≤m := by
    have : a*2<3+(m-2) := by
      by_contra! no
      exact size.not_ge (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) no)
    omega
  have three := (lcd_table H small).2
  have grade := H.grade
  have sp := H.main.split
  have lt := H.main.lt
  have ux := H.ux
  have dist : u=elmDistance e (2*bayWidth d) := by unfold elmDistance;omega
  have lim := (hb_data bad dist (show g=e+4-4*bayHeight d by omega)).2.1
  exact ⟨dep, by omega⟩

open FiveNoFive FiveSuccessorCatalog

theorem qja_limit {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d)
    (small : 2*padicValNat 2 n<4*bayHeight d+2*bayWidth d+14) :
    2^46≤padicValNat 2 n := by
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have ht : t≤9 := by omega
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  obtain ⟨a,ap,room,_,pre,_⟩ := pac_start fail H ht
  have lim := (qja_scale fail H ht ap room pre).2
  exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 46≤Nat.log 2 (padicValNat 2 n))).trans
    (Nat.pow_log_le_self _ (by have := H.large;omega))

#print axioms qja_power
#print axioms qja_floor
#print axioms qja_error
#print axioms qja_scale
#print axioms qja_limit

end FiveSeedForest
