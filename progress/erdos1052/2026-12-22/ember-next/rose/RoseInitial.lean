import RoseArithmetic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rose_initial (big : 1<q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q) :
    ∃x : ℤ, RoseState u q a x (-1) ∧ x.natAbs=elmDistance f (2^a) := by
  let x : ℤ := ((2^a:ℕ):ℤ)-f
  have ab : x.natAbs=elmDistance f (2^a) := by unfold x elmDistance;omega
  have cast := congrArg (Nat.cast : ℕ → ℤ) eq
  rw [Nat.cast_add,Nat.cast_mul,←ab,Nat.cast_pow,Nat.cast_pow,Int.natCast_natAbs,sq_abs,
    Nat.cast_one,Nat.cast_mul] at cast
  push_cast at cast
  have no : ¬(q:ℤ)∣1 := fun dv => by have := Int.le_of_dvd (by decide : (0:ℤ)<1) dv;omega
  refine ⟨x,⟨?_,?_,by exact ⟨-1,by decide⟩,?_⟩,ab⟩
  · intro dv
    have l := dvd_mul_of_dvd_right (dvd_pow dv (by decide : (2:ℕ)≠0)) ((2:ℤ)^u)
    apply no
    apply (dvd_add_right l).mp
    rw [cast]
    exact dvd_mul_left _ _
  · exact fun hn => no (dvd_neg.mp hn)
  have xx : x+f=(2:ℤ)^a := by unfold x;push_cast;ring
  linear_combination cast+(q:ℤ)*xx

theorem rose_exp (qp : 0<q) (cap : q*2^i<2^j) :
    i<j ∧ q<2^(j-i) := by
  have ij : i<j := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_left _ qp).trans_lt cap)
  refine ⟨ij,?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^i))
  rwa [←pow_add,Nat.sub_add_cancel ij.le]

theorem rose_main (hp : 1≤h) (big : 1<q) (split : e=a+c) (lt : a<c)
    (eq : 2^(c-a)*elmDistance f (2^a)^2+1=f*q)
    (cap : q*2^(2*h)<2^(c+1)) (bound : elmDistance f (2^a)*2^h<2^(a+1)) :
    (2*h-1)^2<a*c := by
  let k := c+1-2*h
  let b := a+1-h
  have pos : 0<elmDistance f (2^a) := by
    by_contra! no
    rw [show elmDistance f (2^a)=0 by omega] at eq
    norm_num at eq
    have := Nat.le_of_dvd (by decide : 0<1) (show q∣1 from ⟨f,by rw [mul_comm];exact eq⟩)
    omega
  obtain ⟨hk,kcap⟩ := rose_exp (Nat.zero_lt_of_lt big) cap
  obtain ⟨hb,bcap⟩ := rose_exp pos bound
  have sqbd := acacia_bound big (by omega : 0<c-a) eq
  have uk : c-a≤2*k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [mul_comm 2 k,pow_mul]
    exact sqbd.trans (Nat.pow_le_pow_left kcap.le 2)
  obtain ⟨x,H,xa⟩ := rose_initial big eq
  rw [←xa] at bcap
  have fit : 1+k+a≤c-a+2*b := by unfold k b;omega
  have kg : 2*k=c-a+(e+2-4*h) := by unfold k at uk ⊢;omega
  have bg : 4*b+(c-a)=2*a+(e+2-4*h)+2 := by unfold k at uk;unfold b;omega
  have res := rose_width H kcap uk bcap sqbd fit (acacia_odd eq (by omega))
    (by omega) (by omega) (by omega) (by omega : e=c-a+2*a) kg bg
  have diff : e+2-4*h+2*(2*h-1)=e := by unfold k at uk;omega
  have s := congrArg (fun i : ℕ => i^2) (show c-a+a=c by omega)
  have t := congrArg (fun i : ℕ => i*a) (show c-a+a=c by omega)
  have sq := congrArg (fun i : ℕ => i^2) diff
  have rel := congrArg (fun i : ℕ => i*(e+2-4*h)) diff
  have es := congrArg (fun i : ℕ => i^2) split
  nlinarith only [s,t,sq,rel,es,res]

#print axioms rose_initial
#print axioms rose_exp
#print axioms rose_main

end FiveSeedForest
