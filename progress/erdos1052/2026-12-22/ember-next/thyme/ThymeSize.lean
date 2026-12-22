import ThymeModular

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z t : ℤ}

theorem thyme_size (eq : 1+x*z=(2:ℤ)^m*t) (tp : 0<t)
    (xp : x≠0) (xa : x.natAbs<2^A) (zb : z.natAbs<2^B) :
    m<A+B ∧ t.natAbs<2^(A+B-m) := by
  have na := Int.natAbs_add_le 1 (x*z)
  rw [eq,Int.natAbs_one,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,
    show Int.natAbs 2=2 by rfl] at na
  have upper := Nat.mul_le_mul (show x.natAbs+1≤_ from xa) (show z.natAbs+1≤_ from zb)
  rw [mul_add,add_mul,mul_one,one_mul] at upper
  have pos := Int.natAbs_pos.mpr xp
  apply rose_exp (Int.natAbs_pos.mpr tp.ne')
  rw [pow_add,mul_comm]
  omega

theorem thyme_unit (tp : 0<t) (odd : Odd p) (eq : t^(n+1)*x^p=1) :
    t=1 ∧ x=1 := by
  have pp := odd.pos
  have hp := congrArg Int.natAbs eq
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_one] at hp
  have ht := Nat.eq_one_of_dvd_one (show t.natAbs^(n+1)∣1 from ⟨_,hp.symm⟩)
  have hx := Nat.eq_one_of_dvd_one (show x.natAbs^p∣1 from ⟨_,(mul_comm _ _).trans hp |>.symm⟩)
  have lt := Nat.pow_le_pow_right (Int.natAbs_pos.mpr tp.ne') (show 1≤n+1 by omega)
  rw [pow_one,ht] at lt
  have tt : t=1 := by omega
  rw [tt,one_pow,one_mul] at eq
  have xp : 0<x.natAbs := by
    apply Int.natAbs_pos.mpr
    intro h
    rw [h,zero_pow pp.ne'] at eq
    omega
  have lx := Nat.pow_le_pow_right xp (show 1≤p by omega)
  rw [pow_one,hx] at lx
  by_cases h : x= -1
  · rw [h,odd.neg_one_pow] at eq
    omega
  exact ⟨tt,by omega⟩

theorem thyme_power (tp : 0<t) (odd : Odd p)
    (hit : t^(n+1)*x^p ≡ 1 [ZMOD (2:ℤ)^m]) (tl : t.natAbs<2^L) (xa : x.natAbs<2^A) :
    (m<(n+1)*L+p*A ∧ 2^m≤1+t.natAbs^(n+1)*x.natAbs^p) ∨ t=1 ∧ x=1 := by
  by_cases eq : t^(n+1)*x^p=1
  · exact Or.inr (thyme_unit tp odd eq)
  have dv := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp hit)
  rw [Int.natAbs_pow,show Int.natAbs 2=2 by rfl] at dv
  have lo := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm eq))) dv
  have na := Int.natAbs_sub_le 1 (t^(n+1)*x^p)
  rw [Int.natAbs_one,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at na
  have lt := Nat.pow_lt_pow_left tl (show n+1≠0 by omega)
  have lx := Nat.pow_lt_pow_left xa odd.pos.ne'
  have upper := Nat.mul_le_mul (show t.natAbs^(n+1)+1≤_ from lt) (show x.natAbs^p+1≤_ from lx)
  rw [mul_add,add_mul,mul_one,one_mul] at upper
  have pos : 0<t.natAbs^(n+1) := Nat.pow_pos (Int.natAbs_pos.mpr tp.ne')
  refine Or.inl ⟨?_,lo.trans na⟩
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add,mul_comm (n+1),mul_comm p,pow_mul,pow_mul]
  omega

#print axioms thyme_size
#print axioms thyme_unit
#print axioms thyme_power

end FiveSeedForest
