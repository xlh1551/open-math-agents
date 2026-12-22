import YuccaCheck

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yucca_bits (hit : z∈ivyBase n) : yuccaBits n z=true := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases small : n<4
    · interval_cases n <;> rw [yuccaBits]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤n)
    rw [ivyBase] at hit
    rcases mem_union.mp hit with even|odd
    · obtain ⟨x,h,rfl⟩ := mem_image.mp even
      rw [yuccaBits,if_pos (by omega),show 2*x/2=x by omega]
      exact ih _ (by omega : n+3<n+4) h
    obtain ⟨x,h,rfl⟩ := mem_image.mp odd
    rw [yuccaBits,if_neg (by omega),show (16*x+15)%16=15 by omega,
      show (16*x+15)/16=x by omega,ih n (by omega) h]
    rfl

theorem yucca_even (legal : Ivy z) (ev : z%2=0) : Ivy (z/2) := by
  cases legal with
  | zero => exact Ivy.zero
  | even h => simpa using h
  | ones h => omega

theorem yucca_strip (legal : Ivy (d-1)) (odd : d%8=1) :
    ∃ z : ℕ, Ivy z ∧ d=1+8*z := by
  have a := yucca_even legal (by omega)
  have b := yucca_even a (by omega)
  have c := yucca_even b (by omega)
  exact ⟨_,c,by omega⟩

#print axioms yucca_bits
#print axioms yucca_even
#print axioms yucca_strip

end FiveSeedForest
