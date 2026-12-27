import BaptisiaNumber

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t q r f : ℕ} {S : Finset ℕ}

theorem bap_eleven (D : Data n S) : 11∈S := by
  rcases D.shape with h|h <;> rw [h] <;> decide

-- The filtered child U(f) accounts for only one part of the successor.
-- Its complement after removing 4 and 11 has residue 3 modulo 8.
theorem bap_factor (D : Data n S) (child : ArnSeed n S f) (low : 3≤f)
    (split : t=5*f+2) (eq : 2^t+1=3*q) :
    ∃ H : ℕ, H%8=3 ∧ H∣2^(5*f)+1 ∧ q+1=4*(arnU f*(11*H)) := by
  have odd := (by decide : Odd (5:ℕ)).mul child.odd
  obtain ⟨G,hg⟩ := aty_lift odd (dvd_mul_left f 5)
  have hit := aty_lift odd (dvd_mul_right 5 f)
  have dv : 11∣2^(5*f)+1 := dvd_trans (by decide : 11∣2^5+1) hit
  rw [hg] at dv
  have gp := ((show Nat.Prime 11 by decide).dvd_mul.mp dv).resolve_left
    (child.base.clean _ (bap_eleven D))
  obtain ⟨H,rfl⟩ := gp
  have mod : H%8=3 := by
    have lo : 8∣2^f := pow_dvd_pow 2 low
    have hi : 8∣2^(5*f) := pow_dvd_pow 2 (show 3≤5*f by omega)
    have red := congrArg (fun x : ℕ => x%8) hg
    change (2^(5*f)+1)%8=((2^f+1)*(11*H))%8 at red
    rw [Nat.mul_mod,show (2^f+1)%8=1 by omega,one_mul] at red
    omega
  have div : H∣2^(5*f)+1 := by rw [hg];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  refine ⟨H,mod,div,?_⟩
  rw [split,pow_add] at eq
  rw [arn_identity child.odd,mul_assoc] at hg
  omega

theorem bap_witness (D : Data n S) (child : ArnSeed n S f) (low : 3≤f)
    (split : t=5*f+2) (eq : 2^t+1=3*q) :
    ∃ r : ℕ, r.Prime ∧ r%8=3 ∧ 11*r∣q+1 ∧ r*arnU f∣q+1 := by
  obtain ⟨H,mod,div,price⟩ := bap_factor D child low split eq
  obtain ⟨r,rp,rd,ne⟩ := aph_not_one (by omega : 0<H) (by omega)
  have hit := rd.trans div
  have r2 : r≠2 := by
    intro h
    rw [h] at rd
    omega
  have odd := (by decide : Odd (5:ℕ)).mul child.odd
  refine ⟨r,rp,(aph_eight rp r2 odd hit).resolve_left ne,?_,?_⟩
  · rw [price]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left 11 rd) _) _
  rw [price,mul_comm r]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right rd _)) _

#print axioms bap_eleven
#print axioms bap_factor
#print axioms bap_witness

end FiveSeedForest
