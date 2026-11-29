import FermatFivePrimePeriod

namespace FermatSuccessor

/-- A terminal in the five-seed needs a long exponent after cancellation by
the gcd of the successor exponent and the seed exponent. -/
theorem quinary_size {s a e : ℕ} (sp : s.Prime) (pure : s+1=2*5^a) (seed : s∣5^e+1) :
    2*a*a.gcd e<e := by
  have ap : 0<a := by by_contra! no; rw [Nat.eq_zero_of_le_zero no,pow_zero] at pure; have := sp.two_le; omega
  have big := Nat.le_self_pow ap.ne' 5
  have ep : 0<e := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,pow_zero] at seed
    have := Nat.le_of_dvd (by decide : 0<1+1) seed
    omega
  let g := a.gcd e
  have gd : g∣a := Nat.gcd_dvd_left .. 
  have ge : g∣e := Nat.gcd_dvd_right ..
  have gp := Nat.pos_of_dvd_of_pos gd ap
  let A := a/g
  let E := e/g
  have ea : g*A=a := Nat.mul_div_cancel' gd
  have ee : g*E=e := Nat.mul_div_cancel' ge
  have ex : a*E=e*A := by rw [←ea,←ee]; ring
  have Epos : 0<E := by by_contra! no; rw [Nat.eq_zero_of_le_zero no,mul_zero] at ee; omega
  let : Fact s.Prime := ⟨sp⟩
  have unit : (2:ZMod s)*5^a=1 := by
    have z := congrArg (fun x : ℕ => (x:ZMod s)) pure
    simpa using z.symm
  have neg : (5:ZMod s)^e = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr seed
  have mult := congrArg (fun x : ZMod s => x^E) unit
  simp only [mul_pow,one_pow] at mult
  rw [←pow_mul,ex,pow_mul,neg] at mult
  have cap : s ≤ 2^E+1 := by
    rcases Nat.even_or_odd A with even|odd
    · rw [even.neg_pow,one_pow,mul_one] at mult
      have dvd : s∣2^E-1 := by
        rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.two_pow_pos E)]
        push_cast
        exact sub_eq_zero.mpr mult
      have pos := one_lt_pow₀ (by decide : 1<2) Epos.ne'
      have bound := Nat.le_of_dvd (by omega : 0<2^E-1) dvd
      omega
    · rw [odd.neg_pow,one_pow] at mult
      have dvd : s∣2^E+1 := by
        rw [←ZMod.natCast_eq_zero_iff]
        push_cast
        linear_combination -mult
      exact Nat.le_of_dvd (Nat.succ_pos _) dvd
  have room : 2*a<E := by
    by_contra! low
    have bound := Nat.pow_le_pow_right (by decide : 0<2) low
    have same : 2^(2*a)=4^a := by rw [pow_mul]; rfl
    have diff := Nat.pow_lt_pow_left (by decide : 4<5) ap.ne'
    omega
  calc 2*a*a.gcd e < E*g := Nat.mul_lt_mul_of_pos_right room gp
       _ = e := (Nat.mul_comm _ _).trans ee

/-- A terminal in the five-seed places a restriction directly on the
two-adic and odd parts of its even exponent. -/
theorem quinary_odd_part {s a e : ℕ} (sp : s.Prime) (pure : s+1=2*5^a) (seed : s∣5^e+1) (even : Even e) :
    2^(e.factorization 2-1)<ordCompl[2] e := by
  have ap : 0<a := by by_contra! no; rw [Nat.eq_zero_of_le_zero no,pow_zero] at pure; have := sp.two_le; omega
  have large := Nat.le_self_pow ap.ne' 5
  have ep : 0<e := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,pow_zero] at seed
    have := Nat.le_of_dvd (by decide : 0<1+1) seed
    omega
  have s2 : s≠2 := by omega
  let : Fact s.Prime := ⟨sp⟩
  have neg : (5:ZMod s)^e = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr seed
  have unit : (2:ZMod s)*5^a=1 := by
    have z := congrArg (fun x : ℕ => (x:ZMod s)) pure
    simpa using z.symm
  obtain ⟨L,odd,short⟩ := twice_five_period sp pure
  let u := a.factorization 2
  let k := e.factorization 2
  let v := ordCompl[2] a
  have dec : 2^u*v=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have vo := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two ap.ne' (even_iff_two_dvd.mp ev))
  have oddVL : Odd (v*L) := vo.mul odd
  have kth : k≤u+1 := by
    by_contra! no
    have dvd : 2^(u+2)∣e := (Nat.prime_two.pow_dvd_iff_le_factorization ep.ne').mpr (by change u+2≤k; omega)
    have mult := congrArg (fun x : ZMod s => x^(4*L)) unit
    simp only [mul_pow,short,one_mul,one_pow,←pow_mul] at mult
    have id : a*(4*L)=2^(u+2)*(v*L) := by
      conv_lhs => lhs; rw [←dec]
      rw [pow_add]; ring
    change (5:ZMod s)^(a*(4*L))=1 at mult
    rw [id] at mult
    have good : (5:ZMod s)^(e*(v*L))=1 := orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one mult).trans (mul_dvd_mul_right dvd _))
    have bad := congrArg (fun x : ZMod s => x^(v*L)) neg
    rw [oddVL.neg_pow,one_pow,←pow_mul] at bad
    have zero : ((2:ℕ):ZMod s)=0 := by push_cast; linear_combination bad-good
    exact s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp zero))
  let b := 2^(k-1)
  have ba : b∣a := (Nat.prime_two.pow_dvd_iff_le_factorization ap.ne').mpr (by change k-1≤u; omega)
  have be : b∣e := (Nat.prime_two.pow_dvd_iff_le_factorization ep.ne').mpr (Nat.sub_le ..)
  have lower := Nat.mul_le_mul (Nat.le_of_dvd ap ba) (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left ..) ap) (Nat.dvd_gcd ba be))
  have size := quinary_size sp pure seed
  have kpos : 0<k := Nat.prime_two.factorization_pos_of_dvd ep.ne' (even_iff_two_dvd.mp even)
  have bp : 0<b := by dsimp [b]; positivity
  have decE : 2*b*(ordCompl[2] e)=e := by
    have eq : 2*b=2^k := by dsimp [b]; conv_rhs => rw [show k=k-1+1 by omega,pow_succ']; rfl
    rw [eq]; exact Nat.ordProj_mul_ordCompl_eq_self e 2
  change b<ordCompl[2] e
  apply (Nat.mul_lt_mul_left (by positivity : 0<2*b)).mp
  rw [decE]
  nlinarith only [lower,size]

#print axioms quinary_odd_part
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 400 in
/-- An actual terminal in a five-seed, showing the binary exclusion cannot
hold for all five-seeds. -/
theorem quinary_example : Nat.Prime 1249 ∧ 1249+1=2*5^4 ∧ 1249∣5^312+1 := by
  decide

#print axioms quinary_size
#print axioms quinary_example
end FermatSuccessor
