import SaffronRemainder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem saffron_period (base : R*F+1=2^l) (dv : p∣R) (t : ℕ) :
    ∃ T : ℕ, R*T+1=2^(l*t) ∧ T ≡ F*t [MOD p] ∧ F*t≤T := by
  induction t with
  | zero => exact ⟨0,by simp,by simp [Nat.ModEq],by simp⟩
  | succ t ih =>
    obtain ⟨T,link,rem,low⟩ := ih
    refine ⟨T+F+R*(T*F),?_,?_,?_⟩
    · rw [Nat.mul_succ,pow_add,←link,←base]
      ring
    · rw [Nat.mul_succ]
      exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left dv _)).trans (rem.add_right F)
    rw [Nat.mul_succ]
    omega

theorem saffron_extend (pp : p.Prime) (base : R*F+1=2^l)
    (dv : p∣R) (nof : ¬p∣F) (m : ℕ) :
    ∃ G : ℕ, R*G+1=2^(l*(p*m+1)) ∧ ¬p∣G ∧ m<G := by
  obtain ⟨T,link,rem,low⟩ := saffron_period base dv (p*m+1)
  have fp : 0<F := by by_contra! h;apply nof;rw [show F=0 by omega];exact dvd_zero _
  have high := Nat.le_mul_of_pos_left (p*m+1) fp
  have := Nat.le_mul_of_pos_left m pp.pos
  refine ⟨T,link,?_,by omega⟩
  have md : p*m+1 ≡ 1 [MOD p] := Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
  have eq := rem.trans (md.mul_left F)
  rw [mul_one] at eq
  exact fun h => nof ((eq.dvd_iff (dvd_refl p)).mp h)

#print axioms saffron_period
#print axioms saffron_extend

end FiveSeedForest
