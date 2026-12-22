import KerriaQuadratic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kerria_crt (co : Nat.Coprime A B) (ap : 0<A) (bp : 0<B) :
    ∃ x : ℕ, x<A*B ∧ A∣x ∧ B∣x+1 ∧ A*B∣x*(x+1) := by
  let c := Nat.chineseRemainder co 0 (B-1)
  have left := Nat.modEq_zero_iff_dvd.mp c.property.1
  have right : B∣c.val+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have add := c.property.2.add_right 1
    rw [Nat.sub_add_cancel bp] at add
    exact add.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  exact ⟨c.val,Nat.chineseRemainder_lt_mul co 0 (B-1) ap.ne' bp.ne',
    left,right,mul_dvd_mul left right⟩

theorem kerria_split (eq : A*B=primorial y) :
    ∃ x : ℕ, x<kerriaM y ∧ A∣x ∧ B∣x+1 ∧ kerriaM y∣x*(x+1) := by
  have pos := primorial_pos y
  have ap : 0<A := Nat.pos_of_mul_pos_right (show 0<A*B by omega)
  have bp : 0<B := Nat.pos_of_mul_pos_left (show 0<A*B by omega)
  have co : Nat.Coprime A B := Nat.coprime_of_squarefree_mul (eq.symm ▸ squarefree_primorial y)
  by_cases odd : Odd A
  · have ab : Nat.Coprime A (16*B) :=
      ((Nat.coprime_two_right.mpr odd).pow_right 4).mul_right co
    obtain ⟨x,lt,l,r,hit⟩ := kerria_crt ab ap (by omega)
    rw [show A*(16*B)=kerriaM y by unfold kerriaM;rw [←eq];ring] at lt hit
    exact ⟨x,lt,l,(dvd_mul_left _ _).trans r,hit⟩
  have ob : Odd B := by
    by_contra even
    rw [Nat.odd_iff] at odd even
    have := Nat.eq_one_of_dvd_coprimes co (by omega : 2∣A) (by omega : 2∣B)
    omega
  have ab : Nat.Coprime (16*A) B :=
    ((Nat.coprime_two_left.mpr ob).pow_left 4).mul_left co
  obtain ⟨x,lt,l,r,hit⟩ := kerria_crt ab (by omega) bp
  rw [show 16*A*B=kerriaM y by unfold kerriaM;rw [←eq,mul_assoc]] at lt hit
  exact ⟨x,lt,(dvd_mul_left _ _).trans l,r,hit⟩

#print axioms kerria_crt
#print axioms kerria_split

end FiveSeedForest
