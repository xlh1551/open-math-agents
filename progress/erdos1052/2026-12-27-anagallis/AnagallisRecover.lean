import AnagallisBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {d e t u k : ℕ} {a c : ℤ}

theorem ang_six (kp : 0<k) (ku : k≤3) : k∣6 := by
  interval_cases k <;> decide

-- The multiplier does not need to be recorded. Every possible multiplier
-- divides six, so coprimality recovers the modulus from the norm.
theorem ang_modulus (hd : d.Coprime 6) (he : e.Coprime 6)
    (first : AngCode d t a c) (second : AngCode e u a c) : d=e := by
  obtain ⟨k,kp,ku,x⟩ := first.norm
  obtain ⟨l,lp,lu,y⟩ := second.norm
  have eq : k*d=l*e := by exact_mod_cast x.symm.trans y
  apply Nat.dvd_antisymm
  · apply (hd.of_dvd_right (ang_six lp lu)).dvd_of_dvd_mul_left
    rw [←eq]
    exact dvd_mul_left _ _
  · apply (he.of_dvd_right (ang_six kp ku)).dvd_of_dvd_mul_left
    rw [eq]
    exact dvd_mul_left _ _

theorem ang_coprime (sq : Squarefree d) (hd : d.Coprime 6)
    (code : AngCode d t a c) : d.Coprime c.natAbs := by
  by_contra bad
  obtain ⟨p,pp,pd,pc⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  obtain ⟨k,kp,ku,norm⟩ := code.norm
  have left : (p:ℤ)∣c := Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using pc)
  have mid : (p:ℤ)∣(d:ℤ) := Int.natCast_dvd_natCast.mpr pd
  have right : (p:ℤ)∣a := by
    have h := dvd_add (mid.trans code.line) (dvd_mul_of_dvd_right left (t:ℤ))
    rwa [sub_add_cancel] at h
  have div : (p:ℤ)*p∣(k:ℤ)*d := by
    rw [←norm,pow_two,pow_two]
    exact dvd_add (dvd_add (mul_dvd_mul right right) (mul_dvd_mul right left))
      (mul_dvd_mul left left)
  have cast : p*p∣k*d := by exact_mod_cast div
  have co : (p*p).Coprime k := by
    rw [←pow_two]
    exact ((hd.of_dvd_left pd).of_dvd_right (ang_six kp ku)).pow_left 2
  exact Nat.squarefree_iff_prime_squarefree.mp sq p pp (co.dvd_of_dvd_mul_left cast)

theorem ang_recover (sq : Squarefree d) (hd : d.Coprime 6)
    (first : AngCode d t a c) (second : AngCode d u a c) (td : t<d) (ud : u<d) :
    t=u := by
  have both : (d:ℤ)∣((u:ℤ)-t)*c := by
    rw [show ((u:ℤ)-t)*c=(a-t*c)-(a-u*c) by ring]
    exact dvd_sub first.line second.line
  have div : d∣((u:ℤ)-t).natAbs*c.natAbs := by
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr both
  have cancel := (ang_coprime sq hd first).dvd_of_dvd_mul_right div
  have congr : t ≡ u [MOD d] :=
    Nat.modEq_iff_dvd.mpr (Int.natAbs_dvd_natAbs.mp (by
      simpa only [Int.natAbs_natCast] using cancel))
  exact congr.eq_of_lt_of_lt td ud

#print axioms ang_six
#print axioms ang_modulus
#print axioms ang_coprime
#print axioms ang_recover

end FiveSeedForest
