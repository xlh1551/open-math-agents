import AlchemillaLocal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {E U V A B p : ℕ}

-- The two linear factors of the difference cannot both vanish away from 3.
theorem alc_simple (rep : AlcRep E U V) (other : AlcRep E A B)
    (pp : p.Prime) (dv : p∣E) (gt : 3<p) (same : U*B ≡ A*V [MOD p]) :
    ¬p∣U*B+A*V+V*B := by
  let : Fact p.Prime := ⟨pp⟩
  intro hit
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  have cross := (ZMod.natCast_eq_natCast_iff _ _ _).mpr same
  push_cast at eq cross
  have step : (2*(U:ZMod p)+V)*B=0 := by linear_combination eq+cross
  have lin := (mul_eq_zero.mp step).resolve_right (alc_vnz other dv)
  have norm := alc_zero rep dv
  have vanish : (3:ZMod p)*(V:ZMod p)^2=0 := by
    linear_combination 4*norm-(2*(U:ZMod p)+V)*lin
  have bad := (mul_eq_zero.mp vanish).resolve_right (pow_ne_zero _ (alc_vnz rep dv))
  have zero : ((3:ℕ):ZMod p)=0 := by simpa using bad
  exact gt.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp zero))

theorem alc_lift (rep : AlcRep E U V) (other : AlcRep E A B)
    (large : ∀ p : ℕ, p.Prime → p∣E → 3<p)
    (same : ∀ p : ℕ, p.Prime → p∣E → U*B ≡ A*V [MOD p]) :
    U*B ≡ A*V [MOD E] := by
  have co : E.Coprime (U*B+A*V+V*B) := by
    by_contra bad
    obtain ⟨p,pp,dv,hit⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact alc_simple rep other pp dv (large p pp dv) (same p pp dv) hit
  apply Nat.ModEq.cancel_right_of_coprime co
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  have first := alc_zero rep (dvd_refl E)
  have second := alc_zero other (dvd_refl E)
  linear_combination (B:ZMod E)^2*first-(V:ZMod E)^2*second

theorem alc_cross_lt (rep : AlcRep E U V) (other : AlcRep E A B) :
    U*B<E := by
  have u : U^2<E := by
    rw [←rep.norm]
    have := Nat.mul_pos rep.up rep.vp
    omega
  have b : B^2<E := by
    rw [←other.norm]
    have := Nat.mul_pos other.up other.vp
    omega
  rw [pow_two] at u b
  rcases le_total U B with le|le
  · exact (Nat.mul_le_mul_right _ le).trans_lt b
  exact (Nat.mul_le_mul_left _ le).trans_lt u

theorem alc_recover (rep : AlcRep E U V) (other : AlcRep E A B)
    (large : ∀ p : ℕ, p.Prime → p∣E → 3<p)
    (same : ∀ p : ℕ, p.Prime → p∣E → U*B ≡ A*V [MOD p]) :
    U=A ∧ V=B := by
  have eq := (alc_lift rep other large same).eq_of_lt_of_lt
    (alc_cross_lt rep other) (alc_cross_lt other rep)
  have ua : U∣A := rep.co.dvd_of_dvd_mul_right (by rw [←eq];exact dvd_mul_right _ _)
  have au : A∣U := other.co.dvd_of_dvd_mul_right (by rw [eq];exact dvd_mul_right _ _)
  have first := Nat.dvd_antisymm ua au
  rw [←first] at eq
  exact ⟨first,Nat.eq_of_mul_eq_mul_left rep.up eq.symm⟩

#print axioms alc_simple
#print axioms alc_lift
#print axioms alc_cross_lt
#print axioms alc_recover

end FiveSeedForest
