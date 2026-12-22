import ThymeWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thyme_main (big : 1<q) (split : e=a+c) (lt : a<c)
    (eq : 2^(c-a)*elmDistance f (2^a)^2+1=f*q)
    (cap : q*2^(2*h)<2^(c+1)) (bound : elmDistance f (2^a)*2^h<2^(a+1)) :
    (c-a)^2<(2*e-(c-a))*(e+2-4*h) ∨ c-a=3*a ∧ f=2^a+1 := by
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
  have res := thyme_width H kcap uk bcap sqbd fit (acacia_odd eq (by omega))
    (by omega) (by omega : 2*e-(c-a)=c-a+4*a) kg bg
  rcases res with good|⟨he,rfl⟩
  · exact Or.inl good
  refine Or.inr ⟨he,?_⟩
  have norm := H.norm
  rw [←xa,show Int.natAbs (-1)=1 by rfl,one_pow,mul_one] at eq
  have val : 2^(c-a)+1=(2^a+1)*q := by
    have cast : (2:ℤ)^(c-a)+1=(2^a+1)*q := by linarith only [norm]
    exact_mod_cast cast
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0<q) (eq.symm.trans val)

theorem thyme_regular (high : 1≤h) (split : e=a+c) (lt : a<c)
    (two : 2^(c-a)*elmDistance f (2^a)^2+1=f*q)
    (reg : 2^(c-a)≤2*q^2) (cap : q*2^(2*h)<2^(c+1))
    (bound : elmDistance f (2^a)*2^h<2^(a+1)) :
    (c-a)^2<(2*e-(c-a))*(e+2-4*h) ∨ c-a=3*a ∧ f=2^a+1 := by
  by_cases big : 1<q
  · exact thyme_main big split lt two cap bound
  have oq := Nat.odd_iff.mp (acacia_odd two (by omega))
  have one : q=1 := by omega
  rw [one,one_pow,mul_one] at reg
  rw [one,one_mul] at cap
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show 2^(c-a)≤2^1 from reg)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cap
  left
  rw [show c-a=1 by omega,one_pow]
  exact lt_of_lt_of_le (by omega : 1<2*e-1) (Nat.le_mul_of_pos_right _ (by omega))

#print axioms thyme_main
#print axioms thyme_regular

end FiveSeedForest
