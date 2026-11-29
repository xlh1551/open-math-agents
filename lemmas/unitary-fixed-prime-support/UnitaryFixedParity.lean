import UnitaryBridgeParent

namespace UnitaryFixedSupport

private theorem valuation_congr {a b : ℕ} (ha : a≠0) (hb : b≠0) (h : a≡b [MOD 2*b]) :
    a.factorization 2=b.factorization 2 := by
  let t := b.factorization 2
  have d : 2^t∣b := Nat.prime_two.pow_dvd_iff_le_factorization hb |>.mpr le_rfl
  have next : 2^(t+1)∣2*b := by rw [pow_succ,Nat.mul_comm (2^t)];exact Nat.mul_dvd_mul_left _ d
  have low := Nat.prime_two.pow_dvd_iff_le_factorization ha |>.mp
    ((h.dvd_iff (d.trans (dvd_mul_left b 2))).mpr d)
  have upper : ¬t+1≤a.factorization 2 := by
    intro le
    have := (h.dvd_iff next).mp ((Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr le)
    have lt := (Nat.prime_two.pow_dvd_iff_le_factorization hb).mp this
    change t+1≤t at lt;omega
  omega

/-- In odd base z, the two-adic valuation of z^k+1 depends only on the parity of k. -/
theorem exponent_parity (z k : ℕ) (zo : Odd z) :
    (z^k+1).factorization 2 = if Odd k then (z+1).factorization 2 else 1 := by
  obtain ⟨u,zu⟩ := zo
  have cd : z^2 ≡ 1 [MOD 2*(z+1)] := by
    rw [zu]
    have eq : (2*u+1)^2=1+(2*(2*u+1+1))*u := by ring
    rw [eq];exact (Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  by_cases ko : Odd k
  · rw [if_pos ko]
    obtain ⟨t, kt⟩ := ko
    apply valuation_congr (by positivity) (by positivity)
    have eq := ((cd.pow t).mul_right z).add_right 1
    simpa only [kt,pow_add,pow_one,pow_mul,one_pow,one_mul] using eq
  · rw [if_neg ko]
    obtain ⟨t,kt⟩ := Nat.not_odd_iff_even.mp ko
    have dv : 4∣2*(z+1) := ⟨u+1,by rw [zu];ring⟩
    have eq := ((cd.pow t).of_dvd dv).add_right 1
    have ki : k=2*t := by omega
    have cg : z^k+1≡2 [MOD 2*2] := by simpa only [ki,pow_mul,one_pow] using eq
    exact (valuation_congr (by positivity) (by decide) cg).trans Nat.prime_two.factorization_self

theorem gcd_difference {z d E : ℕ} (zp : 1<z) (odd : Odd d) :
    (z^d-1).gcd (z^E+1)∣2 := by
  let g := (z^d-1).gcd (z^E+1)
  have left : g∣z^d-1 := Nat.gcd_dvd_left ..
  have right : g∣z^E+1 := Nat.gcd_dvd_right ..
  have zpos : 0<z^d := pow_pos (by omega) _
  have first : z^d≡1 [MOD g] := by
    exact (Nat.modEq_iff_dvd' (by omega : 1≤z^d)).mpr left |>.symm
  have one : z^(d*E)≡1 [MOD g] := by simpa only [pow_mul,one_pow] using first.pow E
  have plus := right.trans (by simpa only [one_pow,←pow_mul,Nat.mul_comm E d] using
    odd.nat_add_dvd_pow_add_pow (z^E) 1)
  exact ((one.add_right 1).dvd_iff (dvd_refl g)).mp plus

end UnitaryFixedSupport
