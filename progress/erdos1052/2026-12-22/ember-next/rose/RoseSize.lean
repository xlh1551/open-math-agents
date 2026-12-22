import RoseState

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z : ℤ}

theorem rose_square (H : RoseState u q r x y) :
    ((q:ℤ)*x-y).natAbs^2+2^u*x.natAbs^2≤q^2*x.natAbs^2+2*q*2^r := by
  have alt : ((q:ℤ)*x-y)^2+2^u*x^2≤(q:ℤ)^2*x^2+2*q*2^r := by
    nlinarith only [H.norm,mul_nonneg (by positivity : (0:ℤ)≤2^u) (sq_nonneg x),sq_nonneg y]
  apply Int.ofNat_le.mp
  push_cast
  simpa only [Int.natCast_natAbs,sq_abs] using alt

theorem rose_size (H : RoseState u q r x y)
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (cap : q<2^k) (sqbd : 2^u≤q^2)
    (fit : 1+k+r+2*i≤u+2*b) (lx : x.natAbs*2^i<2^b) :
    z.natAbs*2^(i+w)<2^(b+k) := by
  have cmp := rose_square H
  rw [id,Int.natAbs_mul,Int.natAbs_pow,show Int.natAbs 2=2 by rfl] at cmp
  have main : (z.natAbs*2^(i+w))^2+2^u*(x.natAbs*2^i)^2≤
      q^2*(x.natAbs*2^i)^2+2*q*2^r*(2^i)^2 := by
    have m := Nat.mul_le_mul_right ((2^i)^2) cmp
    rw [pow_add]
    rw [show z.natAbs*(2^i*2^w)=2^w*z.natAbs*2^i by ring,mul_pow,mul_pow x.natAbs]
    simpa only [add_mul,mul_assoc] using m
  have error : 2*q*2^r*(2^i)^2<2^u*(2^b)^2 := by
    apply (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left cap (by decide : 0<2)) (show 0<2^r by positivity))
        (show 0<(2^i)^2 by positivity)).trans_le
    rw [←pow_succ',←pow_mul,←pow_add,←pow_add,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have diff := Nat.mul_le_mul_left (q^2-2^u) (Nat.pow_le_pow_left lx.le 2)
  rw [Nat.sub_mul,Nat.sub_mul] at diff
  have ap := Nat.mul_le_mul_right ((x.natAbs*2^i)^2) sqbd
  have bp := Nat.mul_le_mul_right ((2^b)^2) sqbd
  by_contra! le
  have opp := Nat.pow_le_pow_left le 2
  rw [pow_add 2 b k,mul_pow] at opp
  have lim := Nat.mul_le_mul_left ((2^b)^2) (Nat.pow_le_pow_left cap.le 2)
  rw [mul_comm ((2^b)^2) (q^2)] at lim
  omega

theorem rose_fit (fit : 1+k+v≤u+2*b) (uk : u≤2*k) (n : ℕ) (nv : n*u≤v) :
    1+k+(v-n*u)+2*(n*u)≤u+2*(b+n*k) := by
  have := Nat.mul_le_mul_left n uk
  rw [mul_left_comm n] at this
  omega

theorem rose_run (H : RoseState u q v x y)
    (cap : q<2^k) (sqbd : 2^u≤q^2) (uk : u≤2*k)
    (fit : 1+k+v≤u+2*b) (lx : x.natAbs<2^b)
    (up : 0<u) (nv : n*u≤v) :
    ∃X Y : ℤ,RoseState u q (v-n*u) X Y ∧ X.natAbs*2^(n*u)<2^(b+n*k) := by
  induction n with
  | zero => simpa only [zero_mul,pow_zero,mul_one,add_zero,Nat.sub_zero]
      using (show ∃X Y : ℤ, RoseState u q v X Y ∧ X.natAbs<2^b from ⟨x,y,H,lx⟩)
  | succ n ih =>
    rw [Nat.succ_mul] at nv
    obtain ⟨X,Y,S,ls⟩ := ih (by omega)
    have ur : u≤v-n*u := by omega
    have dv := rose_div S
    rw [min_eq_right ur] at dv
    obtain ⟨Z,id⟩ := dv
    rw [Nat.succ_mul,Nat.succ_mul,show v-(n*u+u)=v-n*u-u by omega,←add_assoc b]
    exact ⟨Z,X,rose_step S up ur id,rose_size S id cap sqbd (rose_fit fit uk n (by omega)) ls⟩

#print axioms rose_square
#print axioms rose_size
#print axioms rose_fit
#print axioms rose_run

end FiveSeedForest
