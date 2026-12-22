import PetuniaErrors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pet_rates (scale : c=G*R)
    (sign : (C=0 ∧ a=1+G*z) ∨ (C≠0 ∧ a+1=G*z))
    (odd : Odd a) (low : 4∣G) (ec : 16∣z*c) (ex : 16∣2*R*c)
    (row : A*(G*z^2+R)%16∈oxalBases C)
    (parity : A*(G*z^2+R)%16=14 ∨ A*z%2=1) :
    OxalRates C (A*(G*z^2+R)) (petJ A z) (petK A a z R)
      (petL A a c z R) (petM A a c z R) := by
  obtain ⟨e₁,e₂⟩ := pet_error A R odd low ec ex
  rcases sign with ⟨rfl,pos⟩|⟨nz,neg⟩
  · obtain ⟨p,q,r⟩ := pet_plus A pos scale
    refine ⟨row,parity,(pet_step_eq (by rw [p] : petK A a z R ≡ petJ A z+A*(G*z^2+R)
      [MOD 16])).1,?_,?_⟩
    · refine (pet_step_eq ?_).2
      rw [q]
      exact Nat.add_modEq_left_iff.mpr (Nat.modEq_zero_iff_dvd.mp e₁)
    refine (pet_step_eq ?_).1
    rw [r]
    exact e₂.add_left _
  obtain ⟨p,q,r⟩ := pet_minus A neg scale
  refine ⟨row,parity,pet_step_neg nz ?_,pet_mid_neg nz ?_,pet_step_neg nz ?_⟩
  · rw [p]
  · rw [q];exact e₁
  rw [r];exact e₂

#print axioms pet_rates

end FiveSeedForest
