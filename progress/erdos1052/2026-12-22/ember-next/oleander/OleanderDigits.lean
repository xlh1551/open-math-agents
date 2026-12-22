import OleanderSign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def OleanderDigit (u q : ℕ) : Prop :=
  ∃w x : ℕ,w≤5*u+12 ∧ x%2=1 ∧ x^2+2^u ≡ x*q [MOD 8*2^w] ∧ 2*2^w≤x ∧ x<3*2^w

theorem oleander_small (nine : 9≤q) (val : OleanderValue u q) (odd : u%2=1) (lt : u<7) :
    OleanderDigit u q := by
  unfold OleanderValue at val
  rcases (show u=1 ∨ u=3 ∨ u=5 by omega) with rfl|rfl|rfl
  · norm_num at val
    have : q=11 := by omega
    subst q
    exact ⟨9,1145,by decide⟩
  · norm_num at val
    rcases (show q=33 ∨ q=17 by omega) with rfl|rfl
    · exact ⟨9,1241,by decide⟩
    exact ⟨2,9,by decide⟩
  norm_num at val
  rcases (show q=113 ∨ q=81 by omega) with rfl|rfl
  · exact ⟨3,17,by decide⟩
  exact ⟨12,9777,by decide⟩

theorem oleander_plus (le : 3≤s) (val : q=1+6*(2^s)^2+4*2^s) :
    OleanderDigit (2*s+1) q := by
  have high := Nat.pow_le_pow_right (by decide : 0<2) le
  refine ⟨s+1,1+4*2^s,by omega,by omega,?_,by rw [pow_succ];omega,by rw [pow_succ];omega⟩
  obtain ⟨l,eq⟩ := (show 4∣2^s from pow_dvd_pow 2 (show 2≤s by omega))
  have step : 2^(2*s+1)=2*(2^s)^2 := by rw [pow_succ',mul_comm 2 s,pow_mul]
  have id : (1+4*2^s)*q=((1+4*2^s)^2+2^(2*s+1))+8*2^(s+1)*(l+24*l^2) := by
    rw [val,step,pow_succ 2 s,eq];ring
  rw [id]
  simp [Nat.ModEq]

#print axioms oleander_small
#print axioms oleander_plus

end FiveSeedForest
