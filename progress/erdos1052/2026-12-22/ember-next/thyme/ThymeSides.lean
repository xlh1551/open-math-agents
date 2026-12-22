import ThymeMain

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ThymeFifth (e d j : ℕ) : Prop :=
  ∃v : ℕ,0<v ∧ e=5*v ∧ ((j=v ∧ d=2^v+1) ∨ (j=4*v ∧ d*(2^v+1)=2^e+1))

def ThymeException (e d j h : ℕ) : Prop :=
  RoseException e d j h ∨ ThymeFifth e d j

theorem thyme_upper (df : d*f=2^e+1) (split : e=a+c) (lt : a<c)
    (big : 1<d) (other : 1<f) (high : 2≤h) (near : elmDistance d (2^c)*2^h≤2^c) :
    (c-a)^2<(2*e-(c-a))*(e+2-4*h) ∨ ThymeException e d c h := by
  obtain ⟨q,ex,one,two⟩ := yew_identity df split lt
  rcases acacia_pair other df split lt two with reg|pair
  · have off := acacia_offset other lt ex two
    obtain ⟨od,dl⟩ := (rose_parity df (by omega)).resolve_right (by omega)
    have even := dvd_pow_self 2 (show c≠0 by omega)
    have odd : elmDistance d (2^c)%2=1 := by unfold elmDistance;omega
    by_cases tiny : elmDistance d (2^c)=1
    · rw [tiny] at one off
      rw [one_pow] at one
      have oq := Nat.odd_iff.mp (acacia_odd two (by omega))
      have := Nat.mul_le_mul_right q dl
      have uno : q=1 := by omega
      rw [uno,one_pow,mul_one] at reg
      have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        (show 2^(c-a)≤2^1 from reg)
      have step : c-a=1 := by omega
      rw [step,uno,mul_one] at one
      have d3 : d=3 := by omega
      have ⟨c2,_⟩ := rose_small_power near high tiny (by unfold elmDistance at tiny;omega)
      exact Or.inr (Or.inl (Or.inl ⟨1,le_rfl,by omega,Or.inr ⟨c2,by omega⟩⟩))
    have lo := rose_close near high
    have lower : 3*elmDistance d (2^c)≤d := by unfold elmDistance at lo ⊢;omega
    have link : 2^c≤d+elmDistance d (2^c) := by unfold elmDistance;omega
    obtain ⟨bd,small⟩ := rose_up_cap odd (by omega) lower link off one
    have upper := rose_scale (u:=0) near (by simpa only [pow_zero,mul_one] using bd)
    rw [Nat.add_zero] at upper
    rcases thyme_regular (by omega) split lt two reg upper (rose_transfer lt ex small near) with good|⟨he,hf⟩
    · exact Or.inl good
    exact Or.inr (Or.inr ⟨a,by omega,by omega,Or.inr ⟨by omega,by rwa [←hf]⟩⟩)
  exact Or.inr (Or.inl (rose_pair pair.1))

theorem thyme_lower (df : d*f=2^e+1) (split : e=a+c) (lt : a<c)
    (other : 1<f) (high : 2≤h) (near : elmDistance f (2^a)*2^h≤2^a) :
    (c-a)^2<(2*e-(c-a))*(e+2-4*h) ∨ ThymeException e f a h := by
  obtain ⟨q,_,_,two⟩ := yew_identity df split lt
  rcases acacia_pair other df split lt two with reg|pair
  · by_cases big : 3<f*q
    · have bd := rose_low_cap two near high big
      rw [Nat.add_sub_of_le lt.le] at bd
      rcases thyme_regular (by omega) split lt two reg bd
        (near.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))) with good|⟨he,hf⟩
      · exact Or.inl good
      exact Or.inr (Or.inr ⟨a,by omega,by omega,Or.inl ⟨rfl,hf⟩⟩)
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
    exact Or.inr (Or.inl (Or.inr ⟨by omega,ae,ff,he⟩))
  exact Or.inr (Or.inl (rose_pair pair.2))

#print axioms thyme_upper
#print axioms thyme_lower

end FiveSeedForest
