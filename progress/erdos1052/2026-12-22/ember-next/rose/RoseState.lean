import AcaciaSides
import Mathlib.Tactic.LinearCombination

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure RoseState (u q r : ℕ) (x y : ℤ) : Prop where
  left : ¬ (q:ℤ)∣x
  right : ¬ (q:ℤ)∣y
  odd : Odd y
  norm : (2:ℤ)^u*x^2-q*x*y+y^2=(q:ℤ)*2^r

variable {x y z : ℤ}

theorem rose_div (H : RoseState u q r x y) :
    (2:ℤ)^min r u∣(q:ℤ)*x-y := by
  have cop : IsCoprime (2:ℤ) y := by
    obtain ⟨n,hn⟩ := H.odd
    exact ⟨-n,1,by rw [hn];ring⟩
  apply cop.pow_left.dvd_of_dvd_mul_right
  rw [show ((q:ℤ)*x-y)*y=2^u*x^2-q*2^r by linear_combination -H.norm]
  exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right _ _)) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (min_le_left _ _)) _)

theorem rose_nonzero (H : RoseState u q r x y) (id : (q:ℤ)*x-y=(2:ℤ)^w*z) :
    ¬ (q:ℤ)∣z := by
  intro no
  apply H.right
  have dv := dvd_mul_of_dvd_right no ((2:ℤ)^w)
  rw [←id] at dv
  exact (dvd_sub_right (dvd_mul_right (q:ℤ) x)).mp dv

theorem rose_step (H : RoseState u q r x y) (up : 0<u) (ur : u≤r)
    (id : (q:ℤ)*x-y=(2:ℤ)^u*z) :
    RoseState u q (r-u) z x := by
  refine ⟨rose_nonzero H id,H.left,?_,?_⟩
  · apply Int.odd_iff.mpr
    by_contra! bad
    have := dvd_mul_of_dvd_right (show 2∣x by omega) (q:ℤ)
    have := dvd_mul_of_dvd_left (dvd_pow_self (2:ℤ) up.ne') z
    obtain ⟨n,hn⟩ := H.odd
    omega
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^u≠0)
  rw [show (2:ℤ)^u*((q:ℤ)*2^(r-u))=q*2^r by rw [mul_left_comm,←pow_add,Nat.add_sub_of_le ur]]
  linear_combination H.norm + (y-2^u*z)*id

#print axioms rose_div
#print axioms rose_nonzero
#print axioms rose_step

end FiveSeedForest
