import PetuniaRow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def petJ (A z : ℕ) := A*z
def petK (A a z R : ℕ) := A*(z*a+R)
def petL (A a c z R : ℕ) := A*(z*(a^2+c)+2*a*R)
def petM (A a c z R : ℕ) := A*(z*(a^3+3*a*c)+R*(3*a^2+2*c))

theorem pet_pairs (A : ℕ) (scale : c=G*R)
    (sign : (C=0 ∧ a=1+G*z) ∨ (C≠0 ∧ a+1=G*z)) :
    OxalChain C G A a c (petJ A z) (petK A a z R) (petL A a c z R) (petM A a c z R) := by
  rcases sign with ⟨zero,pos⟩|⟨neg,eq⟩
  · constructor <;> simp only [OxalPair,zero,if_true,petJ,petK,petL,petM,pos,scale] <;> ring
  constructor <;> simp only [OxalPair,if_neg neg,petJ,petK,petL,petM,scale]
  · calc
      _ = A*(a+1) := by ring
      _ = _ := by rw [eq];ring
  · calc
      _ = A*(a*(a+1)+G*R) := by ring
      _ = _ := by rw [eq];ring
  · calc
      _ = A*((a+1)*(a^2+G*R)+2*a*G*R) := by ring
      _ = _ := by rw [eq];ring
  · calc
      _ = A*((a+1)*(a^3+3*a*(G*R))+G*R*(3*a^2+2*(G*R))) := by ring
      _ = _ := by rw [eq];ring

#print axioms pet_pairs

end FiveSeedForest
