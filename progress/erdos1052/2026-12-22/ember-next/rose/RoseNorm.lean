import RoseSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z : ℤ}

theorem rose_terminal (H : RoseState u q w x y) (wu : w≤u)
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) :
    (2:ℤ)^(u-w)*x^2+2^w*z^2=q*(1+x*z) := by
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^w≠0)
  rw [mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le wu]
  linear_combination H.norm+(y-2^w*z)*id

theorem rose_product (H : RoseState u q w x y) (wu : w≤u)
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (oq : Odd q) :
    2^min w (u-w)≤(1+x*z).natAbs := by
  have eq := rose_terminal H wu id
  have lx : x≠0 := fun h => H.left (by rw [h];exact dvd_zero _)
  have pos : 0<(q:ℤ)*(1+x*z) := by
    rw [←eq]
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have dv : (2:ℤ)^min w (u-w)∣(q:ℤ)*(1+x*z) := by
    rw [←eq]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right _ _)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_left _ _)) _)
  have na := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,show Int.natAbs 2=2 by rfl] at na
  have cp := (Nat.coprime_two_right.mpr oq).symm.pow_left (min w (u-w))
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (right_ne_zero_of_mul pos.ne'))
    (cp.dvd_of_dvd_mul_left na)

theorem rose_shrink {x : ℤ} (nx : ¬ (q:ℤ)∣x) (lx : x.natAbs*2^i<2^b) :
    i<b ∧ x.natAbs<2^(b-i) := by
  have nz : x≠0 := fun h => nx (by rw [h];exact dvd_zero _)
  have ib : i<b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr nz)).trans_lt lx)
  refine ⟨ib,?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^i))
  rwa [←pow_add,Nat.sub_add_cancel ib.le]

theorem rose_end (H : RoseState u q w x y) (wu : w≤u)
    (oq : Odd q) (cap : q<2^k)
    (lx : x.natAbs*2^i<2^b) (sqbd : 2^u≤q^2) (fit : 1+k+w+2*i≤u+2*b) :
    i<b ∧ i+w<b+k ∧ min w (u-w)<(b-i)+(b+k-(i+w)) := by
  have dv := rose_div H
  rw [min_eq_left wu] at dv
  obtain ⟨z,id⟩ := dv
  obtain ⟨ia,xa⟩ := rose_shrink H.left lx
  obtain ⟨ib,zb⟩ := rose_shrink (rose_nonzero H id) (rose_size H id cap sqbd fit lx)
  refine ⟨ia,ib,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ?_⟩
  have na := Int.natAbs_add_le 1 (x*z)
  rw [Int.natAbs_one,Int.natAbs_mul] at na
  have low := rose_product H wu id oq
  have upper := Nat.mul_le_mul (show x.natAbs+1≤_ from xa) (show z.natAbs+1≤_ from zb)
  rw [mul_add,add_mul,mul_one,one_mul] at upper
  have pos : 0<x.natAbs := Int.natAbs_pos.mpr (fun eq => H.left (eq.symm ▸ dvd_zero _))
  rw [pow_add]
  omega

#print axioms rose_terminal
#print axioms rose_product
#print axioms rose_shrink
#print axioms rose_end

end FiveSeedForest
