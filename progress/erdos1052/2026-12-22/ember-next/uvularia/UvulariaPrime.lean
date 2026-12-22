import UvulariaRecord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem uvularia_easy (small : a≤L ∨ a<2) :
    2*a+3*Nat.log 2 a≤u+g+4*L+3*Nat.log 2 (2*g+3)+163 := by
  by_cases zero : a=0
  · simp [zero]
  have h := uvularia_log (a-1)
  rw [Nat.sub_add_cancel (by omega)] at h
  omega

theorem uvularia_prime (bad : PoppyBad e d) (ep : e.Prime)
    (rep : (A:ℤ)*e=C*2^a+c) (co : c.natAbs≤2^L)
    (oa : Odd A) (oc : Odd C) (ac : A≤2^L) (cc : C≤2^L)
    (far : a+2≤e-2*bayWidth d ∨ A≤C) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    2*a+3*Nat.log 2 a≤u+g+4*L+3*Nat.log 2 (2*g+3)+163 := by
  intro u g
  by_cases small : a≤L ∨ a<2
  · exact uvularia_easy small
  obtain ⟨m,q,k,H,_⟩ := dog_prime bad ep
  have ap : 2≤a := by omega
  have la : L<a := by omega
  apply uvularia_record bad H rep co oa oc ac cc ap la
  rcases far with hit|le
  · exact hit
  have low := (uvularia_low oc.pos ap la rep co).trans (Nat.mul_le_mul_right e le)
  have high := Nat.le_of_mul_le_mul_left low oc.pos
  have lg := Nat.le_log_of_pow_le (by decide : 1<2) high
  have dist := H.dist
  omega

#print axioms uvularia_easy
#print axioms uvularia_prime

end FiveSeedForest
