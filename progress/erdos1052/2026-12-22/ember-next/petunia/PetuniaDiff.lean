import PetuniaPairs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pet_plus (A : ℕ) (eq : a=1+G*z) (scale : c=G*R) :
    let B := A*(G*z^2+R)
    petK A a z R=petJ A z+B ∧
    petL A a c z R=petK A a z R+B+A*(G^2*z^3+3*(z*c)) ∧
    petM A a c z R=petL A a c z R+A*(G*z^2*a^2+R+6*a*(z*c)+2*R*c) := by
  simp only [petJ,petK,petL,petM,eq,scale]
  constructor
  · ring
  constructor <;> ring

theorem pet_minus (A : ℕ) (eq : a+1=G*z) (scale : c=G*R) :
    let B := A*(G*z^2+R)
    petK A a z R+petJ A z=B ∧
    petL A a c z R+petK A a z R+B=A*(G^2*z^3+3*(z*c)) ∧
    petM A a c z R+petL A a c z R=A*(G*z^2*a^2+R+6*a*(z*c)+2*R*c) := by
  have e₁ : G*z^2=z*(a+1) := by rw [eq];ring
  have e₂ : G^2*z^3=z*(a+1)^2 := by rw [eq];ring
  have e₃ : z*c=(a+1)*R := by rw [eq,scale];ring
  dsimp only [petJ,petK,petL,petM]
  rw [e₁,e₂,e₃]
  constructor
  · ring
  constructor
  · nlinarith only [congrArg (A*·) e₃]
  nlinarith only [congrArg (A*·) e₃,congrArg (A*a*·) e₃]

#print axioms pet_plus
#print axioms pet_minus

end FiveSeedForest
