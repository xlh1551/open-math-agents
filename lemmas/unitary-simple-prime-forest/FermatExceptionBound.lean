import FermatExceptionCount

namespace FermatSuccessor

/-- Division of the seed exponent by the terminal exponent gives a shorter
positive multiple of the terminal prime. -/
theorem exception_remainder {s a e : ℕ} (sp : s.Prime) (pure : s+1=2*5^a)
    (seed : s∣5^e+1) : s∣5^(e%a)+2^(e/a) := by
  let : Fact s.Prime := ⟨sp⟩
  have unit : (2:ZMod s)*5^a=1 := by
    have z := congrArg (fun x : ℕ => (x:ZMod s)) pure
    simpa using z.symm
  have neg : (5:ZMod s)^e = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr seed
  have mult := congrArg (fun x : ZMod s => x^(e/a)) unit
  simp only [mul_pow,one_pow] at mult
  have eq : (2:ZMod s)^(e/a)*5^e=5^(e%a) := by
    conv_lhs => rhs; rw [←Nat.mod_add_div e a,pow_add,pow_mul]
    calc _ = 5^(e%a)*((2:ZMod s)^(e/a)*(5^a)^(e/a)) := by ring
         _ = _ := by rw [mult,mul_one]
  rw [neg] at eq
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  linear_combination -eq

/-- The possible terminal exponent grows at most as the square root of half
the five-exponent, including when the two exponents are coprime. -/
theorem exception_quadratic {s a e : ℕ} (sp : s.Prime) (pure : s+1=2*5^a)
    (seed : s∣5^e+1) : 2*a < e/a ∧ 2*a*a<e := by
  have ap : 0<a := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,pow_zero] at pure
    have := sp.two_le
    omega
  have jlt := Nat.mod_lt e ap
  have sj := Nat.pow_lt_pow_right (by decide : 1<5) jlt
  have dvd := exception_remainder sp pure seed
  have cap := Nat.le_of_dvd (by positivity : 0<5^(e%a)+2^(e/a)) dvd
  have lower : 2*a<e/a := by
    by_contra! low
    have bound := Nat.pow_le_pow_right (by decide : 0<2) low
    have same : 2^(2*a)=4^a := by rw [pow_mul]; rfl
    have diff := Nat.pow_lt_pow_left (by decide : 4<5) ap.ne'
    omega
  exact ⟨lower,(Nat.mul_lt_mul_of_pos_right lower ap).trans_le (Nat.div_mul_le_self ..)⟩

/-- Two-adic spacing between possible terminal exponents. -/
theorem exception_weight_multiple {s a e : ℕ} (sp : s.Prime) (pure : s+1=2*5^a) (seed : s∣5^e+1) :
    2^(e.factorization 2-1)∣a := by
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
  exact ba

/-- The number T of exceptional primes is bounded by 2(bT)² < e where
b is the forced two-adic spacing of their exponents. -/
theorem exception_count_quadratic {e : ℕ} (ep : 0<e) :
    let b := 2^(e.factorization 2-1)
    let T := (exceptionalRoots e).card
    2*(b*T)^2<e := by
  classical
  let A := exceptionalExponents e
  let b := 2^(e.factorization 2-1)
  have bp : 0<b := by dsimp [b]; positivity
  have count : (exceptionalRoots e).card≤A.card := Finset.card_image_le
  have data {a : ℕ} (mem : a∈A) : 0<a ∧ b∣a ∧ 2*a*a<e := by
    obtain ⟨_,ap,_,dv,sp⟩ := Finset.mem_filter.mp mem
    have eq : exceptionalPrime a+1=2*5^a := by
      dsimp [exceptionalPrime]; have := Nat.one_le_pow a 5 (by decide); omega
    exact ⟨ap,exception_weight_multiple sp eq dv,(exception_quadratic sp eq dv).2⟩
  by_cases nonempty : A.Nonempty
  · let M := A.max' nonempty
    have material := data (A.max'_mem nonempty)
    have bounded : A.card≤M/b := by
      have inc (a : ℕ) (mem : a∈A) : a/b∈Finset.Icc 1 (M/b) := by
        obtain ⟨ap,dv,_⟩ := data mem
        exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le bp).mpr (by simpa using Nat.le_of_dvd ap dv),
          Nat.div_le_div_right (Finset.le_max' A a mem)⟩
      have inj : Set.InjOn (fun a : ℕ => a/b) A := by
        intro a ma c mc eq
        exact (Nat.div_mul_cancel (data ma).2.1).symm.trans
          ((congrArg (·*b) eq).trans (Nat.div_mul_cancel (data mc).2.1))
      have bound := Finset.card_le_card_of_injOn _ inc inj
      simpa using bound
    have le : b*(exceptionalRoots e).card≤M := by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le bp).mp (count.trans bounded)
    change 2*(b*(exceptionalRoots e).card)^2<e
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 2)).trans_lt (by
      simpa only [pow_two,Nat.mul_assoc,M] using material.2.2)
  · have zero : A=∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    rw [zero,Finset.card_empty] at count
    simp [Nat.eq_zero_of_le_zero count,ep]

end FermatSuccessor
