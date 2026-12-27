import AdeniumResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive
variable {S : Finset ℕ}

theorem adm_exclusions (H : Data n S) (fac : padicValNat 2 n=p*r) :
    r+4≠3*p ∧ r+2≠5*p ∧ (∀ m : ℕ, r+1≠m*(p-1)) := by
  obtain ⟨hp,hr⟩ := adm_pair H fac
  refine ⟨by omega,by omega,?_⟩
  intro m eq
  have := (adm_integer H fac m 1).2 eq
  omega

theorem adm_negative_min (H : Data n S) (fac : padicValNat 2 n=p*r)
    (gap : r+t=m*(p-1)) : 5≤t := by
  have := (adm_integer H fac m t).2 gap
  omega

theorem adm_filter (H : Data n S) (fac : padicValNat 2 n=p*r) :
    (r+2=3*p ∨ r+2=5*p ∨ r+4=3*p ∨ r+8=3*p) ↔ (r+2=3*p ∨ r+8=3*p) := by
  obtain ⟨first,second,_⟩ := adm_exclusions H fac
  simp only [first,second,false_or]

#print axioms adm_exclusions
#print axioms adm_negative_min
#print axioms adm_filter

end FiveSeedForest
