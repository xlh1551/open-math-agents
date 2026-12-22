import RueSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem rue_inverse (H : GingerRecord e d j h u g m q k)
    (form : e+c=2^a) (range : u=a+r) (hi : r+3≤a)
    (eq : k+t=2^r) : (c*k+3)*d ≡ 1 [MOD 2^((u+3)/2)] := by
  let w := (u+3)/2
  have inv := (iris_inverse H.witness.lower).of_dvd (pow_dvd_pow 2
    (show w≤u by have := H.far;unfold w;omega))
  have da : 2^w∣2^a*t := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by unfold w;omega)) _
  have va : 2^a*t ≡ 0 [MOD 2^w] := Nat.modEq_zero_iff_dvd.mpr da
  have vb : 2^w ≡ 0 [MOD 2^w] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have key : q ≡ c*k+3 [MOD 2^w] := by
    have drop := (va.add_right (c*k)).add_right 3
    rw [zero_add] at drop
    rcases hyssop_equation H form range eq with ⟨_,z⟩|⟨_,z⟩
    · have step := vb.add_right q
      rw [zero_add,show 2^w+q=2^a*t+c*k+3 from z] at step
      exact step.symm.trans drop
    rw [z]
    simpa only [add_zero] using drop.add vb
  exact (key.symm.mul_right d).trans inv

#print axioms rue_inverse

end FiveSeedForest
