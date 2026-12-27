import AgrostemmaLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {U V X Y h p x r : ℕ}

-- The order-three argument in KerriaFamily applied to the quotient U/V.
theorem ags_order (pp : p.Prime) (large : 3<p) (co : U.Coprime V)
    (dvd : p∣U^2+U*V+V^2) : p%6=1 := by
  let : Fact p.Prime := ⟨pp⟩
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at zero
  have vn : (V:ZMod p)≠0 := by
    intro z
    have usq : (U:ZMod p)^2=0 := by simpa [z] using zero
    have ud : p∣U := (ZMod.natCast_eq_zero_iff _ _).mp (sq_eq_zero_iff.mp usq)
    have vd : p∣V := (ZMod.natCast_eq_zero_iff _ _).mp z
    have := Nat.eq_one_of_dvd_coprimes co ud vd
    omega
  let a := (U:ZMod p)/(V:ZMod p)
  have root : a^2+a+1=0 := by
    unfold a
    field_simp
    linear_combination zero
  have ne : a≠0 := by
    intro z
    simp [z] at root
  have cube : a^3=1 := by linear_combination (a-1)*root
  have three := (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _
    (orderOf_dvd_of_pow_eq_one cube)
  rcases three with one|ord
  · have eq := orderOf_eq_one_iff.mp one
    rw [eq] at root
    have bad : (↑(3:ℕ):ZMod p)=0 := by push_cast;linear_combination root
    have := Nat.le_of_dvd (by decide : 0<3) ((ZMod.natCast_eq_zero_iff _ _).mp bad)
    omega
  have fer : a^(p-1)=1 := ZMod.pow_card_sub_one_eq_one ne
  have dv := orderOf_dvd_of_pow_eq_one fer
  rw [ord] at dv
  have parity := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  omega

theorem ags_eligible (large : 3≤x) (co : Nat.Coprime (8*X) (8*Y+1))
    (safe : ∀ p : ℕ, p.Prime → p≤x → ¬p∣agsNorm X Y)
    (pp : p.Prime) (dvd : p∣agsNorm X Y) : x<p ∧ p%6=1 := by
  have gt : x<p := lt_of_not_ge fun le => safe p pp le dvd
  exact ⟨gt,ags_order pp (large.trans_lt gt) co dvd⟩

theorem ags_safe (pos : 0<r) (lt : r<p) (hit : h ≡ r [MOD p]) : ¬p∣h := by
  intro dv
  have rd := Nat.modEq_zero_iff_dvd.mp (hit.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv))
  exact lt.not_ge (Nat.le_of_dvd pos rd)

#print axioms ags_order
#print axioms ags_eligible
#print axioms ags_safe

end FiveSeedForest
