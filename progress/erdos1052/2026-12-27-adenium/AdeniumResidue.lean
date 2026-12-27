import FiveNoFiveBinary

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive
variable {S : Finset ℕ}

-- Local version of CassiaSeed.cassia_index_residue with just the base import.
theorem adm_index_residue (D : Data n S) (dvd : b∣padicValNat 2 n) : b%3≠2 := by
  intro bad
  obtain ⟨p,pr,pb,pm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 b bad
  have := index_one_mod_six D pr (pb.trans dvd)
  omega

theorem adm_divisor (H : Data n S) (dvd : a∣padicValNat 2 n) : a%6=1 := by
  have res := H.residue
  have cut := adm_index_residue H dvd
  have odd : ¬2∣a := fun h => (show ¬2∣padicValNat 2 n by omega) (h.trans dvd)
  have three : ¬3∣a := fun h => (show ¬3∣padicValNat 2 n by omega) (h.trans dvd)
  omega

theorem adm_pair (H : Data n S) (fac : padicValNat 2 n=p*r) : p%6=1 ∧ r%6=1 := by
  exact ⟨adm_divisor H ⟨r,fac⟩,adm_divisor H ⟨p,fac.trans (mul_comm p r)⟩⟩

theorem adm_rational (H : Data n S) (fac : padicValNat 2 n=p*r) (m b t : ℕ) :
    (b*r=m*(p-1)+t → t%6=b%6) ∧ (b*r+t=m*(p-1) → (t+b)%6=0) := by
  obtain ⟨hp,hr⟩ := adm_pair H fac
  have base : 6∣m*(p-1) := dvd_mul_of_dvd_right (show 6∣p-1 by omega) m
  have br : b*r%6=b%6 := by rw [Nat.mul_mod,hr,mul_one,Nat.mod_mod]
  constructor <;> intro eq <;> omega

theorem adm_integer (H : Data n S) (fac : padicValNat 2 n=p*r) (m t : ℕ) :
    (r=m*(p-1)+t → t%6=1) ∧ (r+t=m*(p-1) → t%6=5) := by
  have h := adm_rational H fac m 1 t
  rw [one_mul] at h
  constructor
  · exact h.1
  intro gap
  have := h.2 gap
  omega

#print axioms adm_index_residue
#print axioms adm_divisor
#print axioms adm_pair
#print axioms adm_rational
#print axioms adm_integer

end FiveSeedForest
