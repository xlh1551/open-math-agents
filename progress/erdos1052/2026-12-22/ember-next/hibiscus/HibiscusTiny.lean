import HibiscusForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

abbrev HibiscusSmall (h a x : ℕ) :=
  (2^(4*h-1)+1)%(2^a+x)≠0 ∨ ((2^(4*h-1)+1)/(2^a+x))%3≠1

def hibiscusOdd (h a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => hibiscusOdd h a i && decide (HibiscusSmall h a (2*i+1))

def hibiscusTiny (h : ℕ) : ℕ → Bool
  | 0 => true
  | a+1 => hibiscusTiny h a &&
      (if h≤a+1 then hibiscusOdd h a (2^(a+1-h)) else true)

theorem hibiscus_tiny (odd : Odd h) (low : 3≤h) (high : h≤9) :
    hibiscusTiny h (2*h)=true := by
  have := Nat.odd_iff.mp odd
  rcases (show h=3 ∨ h=5 ∨ h=7 ∨ h=9 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel

theorem hibiscus_tiny_a (ok : hibiscusTiny h n=true) (ha : h≤a+1) (lt : a<n) :
    hibiscusOdd h a (2^(a+1-h))=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hibiscusTiny,Bool.and_eq_true] at ok
    rcases (show a<n ∨ a=n by omega) with low|rfl
    · exact ih ok.1 low
    rw [if_pos ha] at ok
    exact ok.2

theorem hibiscus_tiny_i (ok : hibiscusOdd h a n=true) (lt : i<n) :
    HibiscusSmall h a (2*i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hibiscusOdd,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases (show i<n ∨ i=n by omega) with low|rfl
    · exact ih ok.1 low
    exact ok.2

theorem hibiscus_tiny_edge (H : NettleUpper e d f a j h q)
    (odd : Odd h) (high : h≤9) (eq : e+1=4*h)
    (res : d%3=1) (near : 3*(2^j-d+1)*2^h<8*2^j) : False := by
  obtain ⟨_,ha,x,fx,_,⟨i,rfl⟩,cap⟩ := hibiscus_delta H near
  have split := H.split
  have lt := H.lt
  have all := hibiscus_tiny_a (hibiscus_tiny odd H.high high) ha (by omega)
  rw [show a+2-h=a+1-h+1 by omega,pow_succ] at cap
  have test := hibiscus_tiny_i all (by omega : i<2^(a+1-h))
  unfold HibiscusSmall at test
  rw [show 4*h-1=e by omega,←fx,←H.df,Nat.mul_div_cancel _ (by have := H.other;omega : 0<f)] at test
  exact (test.resolve_right (by omega)) (Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _))

#print axioms hibiscus_tiny
#print axioms hibiscus_tiny_a
#print axioms hibiscus_tiny_i
#print axioms hibiscus_tiny_edge

end FiveSeedForest
