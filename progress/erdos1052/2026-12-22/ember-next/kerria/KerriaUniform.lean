import KerriaProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem kerria_missing {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (div : kerriaQ y∣padicValNat 2 n-padicValNat 2 n%16) :
    let e := padicValNat 2 n
    let g := e+4-4*bayHeight d
    (g=e%16 ∧ 3≤g ∧ g%3≠2 ∧ JasminePossible e g) ∨
      (e%16+4*y+8≤g ∧ 2^(e%16+4*y+20)≤e) := by
  intro e g
  rcases kerria_failure D free bad with hit|⟨p,pp,z,no,le,big⟩
  · exact Or.inl hit
  have high : y<p := by
    by_contra! low
    exact no ((kerria_dvd pp z low).trans div)
  right
  unfold g e
  exact ⟨by omega,(Nat.pow_le_pow_right (by decide : 0<2) (by omega :
    padicValNat 2 n%16+4*y+20≤padicValNat 2 n%16+4*p+16)).trans big⟩

theorem kerria_uniform {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (form : padicValNat 2 n=16*q*k+t) (small : t<16)
    (div : kerriaQ y∣q) (bound : q≤4^y) (cap : k≤32768*4^y) :
    let e := padicValNat 2 n
    let h := bayHeight d
    4*h+Nat.log 2 e≤e+15 ∨
      (e+4-4*h=t ∧ 3≤t ∧ t%3≠2 ∧ JasminePossible e t) := by
  intro e h
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  have residue : padicValNat 2 n%16=t := by rw [form,mul_assoc];omega
  have hit : kerriaQ y∣padicValNat 2 n-padicValNat 2 n%16 := by
    rw [residue,form,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div 16) k
  have low : padicValNat 2 n<2^(padicValNat 2 n%16+4*y+20) := by
    rw [residue,form]
    exact (kerria_scale bound cap small).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨eq,a,b,c⟩ := (kerria_missing D free (Nat.lt_of_not_ge ok) hit).resolve_right
    (fun h => (Nat.not_le.mpr low) h.2)
  rw [residue] at eq
  unfold e h
  exact Or.inr ⟨eq,eq ▸ a,eq ▸ b,eq ▸ c⟩

#print axioms kerria_missing
#print axioms kerria_uniform

end FiveSeedForest
