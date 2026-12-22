import RoseGeometric

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rose_two (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1)
    (le : j≤e) (near : elmDistance d (2^j)*2^h≤2^j) :
    elmDistance e (2*j)^2+8*e*h<2*e*(e+2) ∨ RoseException e d j h := by
  by_cases hp : 1≤h
  · exact (rose_geometric big dv proper hp near).imp_left (rose_from_geometry le hp)
  have ep : 0<e := by by_contra! no;rw [show e=0 by omega,pow_zero] at proper;omega
  have cmp : elmDistance e (2*j)≤e := by unfold elmDistance;omega
  left
  rw [show h=0 by omega,mul_zero,add_zero]
  nlinarith only [ep,Nat.pow_le_pow_left cmp 2]

theorem rose_four (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1)
    (le : j≤e) (near : elmDistance d (2^j)*2^h≤2^j) :
    elmDistance e (2*j)^2+8*e*h<2*e*(e+4) ∨ RosePair e d j := by
  rcases rose_two big dv proper le near with ok|pair|⟨rfl,rfl,rfl,rfl⟩
  · exact Or.inl (ok.trans_le (Nat.mul_le_mul_left _ (by omega)))
  · exact Or.inr pair
  left
  decide

theorem rose_five :
    1<(3:ℕ) ∧ 3∣2^5+1 ∧ 3<2^5+1 ∧ elmDistance 3 (2^2)*2^2≤2^2 ∧
    2*(5-2)≤(2*2-1)^2 ∧ 2*5*(5+2)≤elmDistance 5 (2*2)^2+8*5*2 ∧
    ¬RosePair 5 3 2 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  rintro ⟨u,_,eq,_⟩
  omega

#print axioms rose_two
#print axioms rose_four
#print axioms rose_five

end FiveSeedForest
