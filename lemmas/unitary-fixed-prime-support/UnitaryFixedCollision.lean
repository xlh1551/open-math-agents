import UnitaryFixedParity

namespace UnitaryFixedSupport

private theorem val_mul {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    (x*y).factorization 2=x.factorization 2+y.factorization 2 := by
  rw [Nat.factorization_mul hx.ne' hy.ne'];rfl

/-- Arithmetic form of the opposite-order collision considered in @Masselorc's project note 211809. -/
theorem no_collision {z a j e f : ℕ} (zl : 5≤z) (zo : Odd z) (ap : 0<a)
    (jp : 0<j) (fe : f<e)
    (bal : 2^j*(2^a+1)*(z^e+1)=(2^j*2^a+1)*(z^f+1)*z^(e-f)) : False := by
  let A := 2^a
  let c := 2^j
  let d := e-f
  have zpos : 0<z := by omega
  have c2 : 2∣c := dvd_pow_self 2 jp.ne'
  have a2 : 2∣A := dvd_pow_self 2 ap.ne'
  have high : 1<c := one_lt_pow₀ (by decide : 1<(2:ℕ)) jp.ne'
  have cpos : 0<c := by omega
  have apos : 0<A := by dsimp [A];positivity
  have zn : Odd (z^d) := zo.pow
  have ac2 : 2∣c*A := c2.trans (dvd_mul_right c A)
  have ea : c*(A+1)*(z^e+1)=(c*A+1)*(z^f+1)*z^d := bal
  have hval := congrArg (fun t : ℕ => t.factorization 2) ea
  change (c*(A+1)*(z^e+1)).factorization 2=((c*A+1)*(z^f+1)*z^d).factorization 2 at hval
  rw [val_mul (by positivity) (by positivity),val_mul cpos (by positivity),
    val_mul (by positivity) (by positivity),val_mul (by positivity) (by positivity),
    show c.factorization 2=j from Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣A+1),
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣c*A+1),
    Nat.factorization_eq_zero_of_not_dvd (by have := Nat.odd_iff.mp zn;omega : ¬2∣z^d),
    exponent_parity z e zo,exponent_parity z f zo] at hval
  have valpos : 1≤(z+1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega)
    (by have := Nat.odd_iff.mp zo;omega)
  have key : ¬Odd e ∧ Odd f ∧ (z+1).factorization 2=j+1 := by
    split_ifs at hval <;> simp_all <;> omega
  have dd : Odd d := Nat.odd_iff.mpr (by
    have ef := key.1;rw [Nat.odd_iff] at ef
    have ff := Nat.odd_iff.mp key.2.1;dsimp [d];omega)
  have dw : 2*c∣z+1 := by
    rw [show 2*c=2^(j+1) by simp [c,pow_succ,Nat.mul_comm]]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr key.2.2.ge
  have ceiling := Nat.le_of_dvd (by omega : 0<z+1) dw
  have ed : e=f+d := by dsimp [d];omega
  have vpos : 0<z^d := pow_pos zpos _
  have lessc : c-1+1=c := by omega
  have lessv : z^d-1+1=z^d := by omega
  have reduce : (c*A+1)*(z^d-1)=(c-1)*(z^e+1) := by
    rw [ed,pow_add] at ea ⊢
    zify [show 1≤c by omega,show 1≤z^d by omega] at ea ⊢
    linarith only [ea]
  have ddv : z^d-1∣(c-1)*(z^e+1) := ⟨c*A+1,reduce.symm.trans (Nat.mul_comm ..)⟩
  have squeeze : z^d-1∣(c-1)*2 :=
    (dvd_mul_gcd_of_dvd_mul ddv).trans (Nat.mul_dvd_mul_left _ (gcd_difference (by omega) dd))
  have upper := Nat.le_of_dvd (by omega : 0<(c-1)*2) squeeze
  have dp : d≠0 := by dsimp [d];omega
  have lower := Nat.le_self_pow dp z
  have eqz : z+1=2*c := by omega
  have one : d=1 := by
    by_contra ne
    have sq := Nat.pow_le_pow_right zpos (show 2≤d by omega)
    rw [pow_two] at sq
    nlinarith
  rw [one,pow_one] at reduce
  have ce : 2*(c-1)=z-1 := by omega
  have final : z^e=2*c*A+1 := by
    rw [←ce] at reduce
    have hh : (c-1)*(2*(c*A+1))=(c-1)*(z^e+1) := by rw [←reduce];ring
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0<c-1) hh
    rw [Nat.mul_assoc 2 c A];omega
  have codd : Odd (c-1) := Nat.odd_iff.mpr (by omega)
  have off : (c-1).Coprime 2 := Nat.coprime_two_right.mpr codd
  have zd : z-1∣z^e-1 := Nat.sub_one_dvd_pow_sub_one z e
  have cd : c-1∣z^e-1 := (show c-1∣z-1 by rw [←ce];exact dvd_mul_left _ _).trans zd
  rw [final,Nat.add_sub_cancel] at cd
  have twopow : 2*c*A=2^(1+j+a) := by simp [c,A,pow_add]
  rw [twopow] at cd
  have uni := Nat.le_of_dvd (by decide : 0<1) ((off.pow_right (1+j+a)).dvd_of_dvd_mul_right
    (by simpa using cd : c-1∣1*2^(1+j+a)))
  omega

end UnitaryFixedSupport
