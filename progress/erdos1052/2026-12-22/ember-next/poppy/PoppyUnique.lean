import PoppyCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem poppy_cancel {P : ℕ} (od : d%2=1) (og : g%2=1) (ou : u%2=1)
    (a : P=1 ∨ P=2^u) (c : R=1 ∨ R=2^u) (eq : P*d=R*g) : d=g := by
  have dv : 2∣2^u := pow_dvd_pow 2 (show 1≤u by omega)
  have even (m : ℕ) : 2∣2^u*m := dvd_mul_of_dvd_left dv _
  rcases a with rfl|rfl <;> rcases c with rfl|rfl
  · simpa using eq
  · rw [one_mul] at eq
    have := even g
    omega
  · rw [one_mul] at eq
    have := even d
    omega
  exact Nat.eq_of_mul_eq_mul_left (by positivity) eq

theorem poppy_ordered (H : PoppyRecord e d b s m z h u q x)
    (J : PoppyRecord f g b s m z l v p y) (le : h≤l) : e=f ∧ d=g := by
  have eq := poppy_quotient H J
  subst p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := poppy_compare H J le
  obtain ⟨M,a,L⟩ := H.link
  obtain ⟨N,c,R⟩ := J.link
  rw [mul_assoc] at L R
  exact ⟨rfl,poppy_cancel H.odd J.odd H.ou a c (by omega)⟩

theorem poppy_unique (H : PoppyRecord e d b s m z h u q x)
    (J : PoppyRecord f g b s m z l v p y) : e=f ∧ d=g := by
  rcases le_total h l with le|ge
  · exact poppy_ordered H J le
  obtain ⟨a,c⟩ := poppy_ordered J H ge
  exact ⟨a.symm,c.symm⟩

#print axioms poppy_cancel
#print axioms poppy_ordered
#print axioms poppy_unique

end FiveSeedForest
