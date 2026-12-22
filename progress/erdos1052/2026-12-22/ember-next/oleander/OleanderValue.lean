import OleanderMinus

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oleander_value (H : NettleUpper e d f a c h q) (ep : e.Prime)
    (odd : Odd e) (ne : ¬3∣d) (bd : 2^(c-a)<2*q) (far : 8*q<e) :
    OleanderValue (c-a) q ∧ (c-a)%2=1 := by
  have ou : (c-a)%2=1 := by
    have := Nat.odd_iff.mp odd
    have := H.split
    have := H.lt
    omega
  obtain ⟨fm,dm⟩ := sorrel_pair ep odd ((mul_comm f d).trans H.df) ne
  have rel := dm.add (fm.mul_left (2^(c-a)))
  rw [H.ex,mul_comm _ 3] at rel
  have := (oleander_limit ou).2
  have pos : 0<2^(c-a) := by positivity
  exact ⟨oleander_exact ep odd H.split H.lt (by omega) (by omega) rel,ou⟩

theorem oleander_nine (H : NettleUpper e d f a c h q)
    (val : OleanderValue (c-a) q) (odd : (c-a)%2=1) : 9≤q := by
  unfold OleanderValue at val
  by_cases one : c-a=1
  · rw [one] at val
    norm_num at val
    rcases val with hq|hq
    · omega
    have eq : q=3 := by omega
    have rel : 1^2+2^(c-a) ≡ 1*q [MOD 2^c] := by rw [one,eq];rfl
    have same := nettle_unique H.small H.odd H.oq (by decide) H.main rel
    have := same.eq_of_lt_of_lt H.below (H.big.trans H.below)
    have := H.big
    omega
  have pos : 0<2^((c-a+3)/2) := by positivity
  have := (oleander_limit odd).2
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤c-a by omega)
  omega

theorem oleander_room (nine : 9≤q) (bd : 2^u<2*q) (far : 8*q<e)
    (split : e=a+c) (lt : a<c) : 5*u+15≤c := by
  by_cases sm : u≤4
  · omega
  have le : 4≤u := by omega
  have big : 4*u≤2^u := by
    clear sm bd
    induction u,le using Nat.le_induction with
    | base => decide
    | succ u hu ih => rw [pow_succ];omega
  omega

#print axioms oleander_value
#print axioms oleander_nine
#print axioms oleander_room

end FiveSeedForest
