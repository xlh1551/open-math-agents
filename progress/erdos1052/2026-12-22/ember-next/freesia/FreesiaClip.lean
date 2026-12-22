import FreesiaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def freesiaClip (q W : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, a, b => (1 % Nat.gcd b W != (a*q) % Nat.gcd b W) ||
      (freesiaClip q W k a (2*b) && freesiaClip q W k (a+15*b) (16*b))

theorem freesia_clip {W : ℕ} (main : 1 ≡ d*q [MOD W])
    (ok : freesiaClip q W k a b=true)
    (legal : Ivy z) (eq : d=a+b*z) : False := by
  induction k generalizing a b z with
  | zero => simp [freesiaClip] at ok
  | succ k ih =>
    have mod : d ≡ a [MOD b] := by
      rw [eq,add_comm]
      exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
    have hit := (main.of_dvd (Nat.gcd_dvd_right b W)).trans
      ((mod.of_dvd (Nat.gcd_dvd_left b W)).mul_right q)
    unfold Nat.ModEq at hit
    simp only [freesiaClip,hit,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at ok
    rcases yucca_split legal with ⟨t,rfl,word⟩|⟨t,rfl,word⟩
    · exact ih ok.1 word (by rw [eq];ring)
    exact ih ok.2 word (by rw [eq];ring)

theorem freesia_limit : ∀ i : Fin 180,
    freesiaClip (1+2*(i.val+1)^2) (2^31) 20 1 1=true := by
  decide +kernel

#print axioms freesia_clip
#print axioms freesia_limit

end FiveSeedForest
