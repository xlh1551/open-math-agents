import RoseCaps

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def RosePair (e d j : ℕ) : Prop :=
  ∃u : ℕ,1≤u ∧ e=3*u ∧ ((j=u ∧ d=2^u+1) ∨ (j=2*u ∧ d+2^u=2^(2*u)+1))

def RoseException (e d j h : ℕ) : Prop :=
  RosePair e d j ∨ (e=5 ∧ j=2 ∧ d=3 ∧ h=2)

theorem rose_pair (hit : AcaciaPair e d j) : RoseException e d j h := by
  obtain ⟨u,le,eq,side⟩ := hit
  exact Or.inl ⟨u,by omega,eq,side⟩

theorem rose_regular (hp : 1≤h) (split : e=a+c) (lt : a<c)
    (two : 2^(c-a)*elmDistance f (2^a)^2+1=f*q)
    (reg : 2^(c-a)≤2*q^2) (cap : q*2^(2*h)<2^(c+1))
    (bound : elmDistance f (2^a)*2^h<2^(a+1)) :
    (2*h-1)^2<a*c := by
  by_cases big : 1<q
  · exact rose_main hp big split lt two cap bound
  have oq := Nat.odd_iff.mp (acacia_odd two (by omega))
  have one : q=1 := by omega
  rw [one,one_pow,mul_one] at reg
  rw [one,one_mul] at cap
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show 2^(c-a)≤2^1 from reg)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cap
  have hd : 2*h-1≤a := by omega
  have pos : 0<a := by omega
  rw [sq]
  exact (Nat.mul_le_mul hd hd).trans_lt (Nat.mul_lt_mul_of_pos_left lt pos)

theorem rose_parity (df : d*f=2^e+1) (ep : 0<e) : d%2=1 ∧ 3≤d ∨ d=1 := by
  have dv := dvd_pow_self 2 ep.ne'
  have od : Odd (d*f) := Nat.odd_iff.mpr (by omega)
  have := Nat.odd_iff.mp (Nat.odd_mul.mp od).1
  omega

theorem rose_small_power (near : D*2^h≤2^a) (high : 2≤h) (one : D=1)
    (limit : 2^a≤4) : a=2 ∧ h=2 := by
  rw [one,one_mul] at near
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp near
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (show 2^a≤2^2 from limit)
  omega

theorem rose_lower (df : d*f=2^e+1) (split : e=a+c) (lt : a<c)
    (other : 1<f) (high : 2≤h) (near : elmDistance f (2^a)*2^h≤2^a) :
    (2*h-1)^2<a*c ∨ RoseException e f a h := by
  obtain ⟨q,_,_,two⟩ := yew_identity df split lt
  rcases acacia_pair other df split lt two with reg|pair
  · by_cases big : 3<f*q
    · have bd := rose_low_cap two near high big
      rw [Nat.add_sub_of_le lt.le] at bd
      apply Or.inl
      exact rose_regular (by omega) split lt two reg bd
        (near.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
    have oq := Nat.odd_iff.mp (acacia_odd two (by omega))
    have lf := ((rose_parity ((mul_comm f d).trans df) (by omega)).resolve_right (by omega)).2
    have lq := Nat.mul_le_mul_right q lf
    have one : q=1 := by omega
    rw [one,mul_one] at two big
    have ff : f=3 := by omega
    have up : 2≤2^(c-a) := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤c-a by omega)
    have pos := acacia_positive other ((mul_comm f d).trans df) (by omega) a
    have pow : elmDistance f (2^a)^2≤1 := by
      have := Nat.mul_le_mul_right (elmDistance f (2^a)^2) up
      omega
    have de : elmDistance f (2^a)=1 := by nlinarith only [pow,pos]
    have ⟨ae,he⟩ := rose_small_power near high de (by unfold elmDistance at de;omega)
    rw [de,one_pow,mul_one] at two
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (show 2^(c-a)≤2^1 by omega)
    exact Or.inr (Or.inr ⟨by omega,ae,ff,he⟩)
  exact Or.inr (rose_pair pair.2)

#print axioms rose_pair
#print axioms rose_regular
#print axioms rose_parity
#print axioms rose_small_power
#print axioms rose_lower

end FiveSeedForest
