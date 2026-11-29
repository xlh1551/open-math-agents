import EvenFiveRoughIndices
namespace FermatMinimalPeriods

/-- This witness obstructs a prime Fermat core at exponent index r. -/
def obstruction (r : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p%6=5 ∧ p∣2^r-1

private theorem divisor_power {p t : ℕ} : p∣2^t-1 ↔ (2:ZMod p)^t=1 := by
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.two_pow_pos t)]
  push_cast
  exact sub_eq_zero

/-- Given the Dirichlet progression theorem, the divisibility-minimal
obstruction indices have arbitrarily large least prime factor. Every
witness at one of these indices has that exact multiplicative order. -/
theorem minimal_of_progressions
    (primesInAP : ∀ (n : ℕ) {q a : ℕ}, q≠0 → a.Coprime q →
      ∃ p > n, p.Prime ∧ p ≡ a [MOD q]) (B : ℕ) :
    ∃ d>max B 1, (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧ obstruction d ∧
      (∀ t : ℕ, t∣d → t<d → ¬obstruction t) ∧
      (∀ p : ℕ, p.Prime → p%6=5 → p∣2^d-1 → orderOf (2:ZMod p)=d) := by
  classical
  obtain ⟨R,large,rough,bad⟩ :=
    EvenFiveSource.rough_obstructions_of_primes_in_progressions primesInAP (max B 1) 1
  have ex : ∃ d : ℕ, d∣R ∧ obstruction d := ⟨R,dvd_refl _,bad⟩
  let d := Nat.find ex
  obtain ⟨dr,obs⟩ := Nat.find_spec ex
  change d∣R at dr
  change obstruction d at obs
  have one : 1<d := by
    have pos := Nat.pos_of_dvd_of_pos dr (by omega)
    by_contra! no
    have eq : d=1 := by omega
    obtain ⟨p,hp,_,dv⟩ := obs
    rw [eq] at dv
    exact hp.not_dvd_one dv
  have high : max B 1<d := by
    by_contra! low
    exact rough d one low dr
  have min' {t : ℕ} (td : t∣d) (lt : t<d) (bad' : obstruction t) : False :=
    Nat.find_min ex lt ⟨td.trans dr,bad'⟩
  refine ⟨d,high,(fun s small big dv => rough s small (big.trans (le_max_left ..)) (dv.trans dr)),
    obs,(fun _ td lt bad' => min' td lt bad'),?_⟩
  intro p hp res dv
  let o := orderOf (2:ZMod p)
  have od : o∣d := orderOf_dvd_of_pow_eq_one (divisor_power.mp dv)
  have le := Nat.le_of_dvd (by omega : 0<d) od
  change o=d
  by_contra miss
  apply min' od (by omega)
  exact ⟨p,hp,res,divisor_power.mpr (pow_orderOf_eq_one _)⟩

/-- Every arithmetic progression contains a whole subprogression on which
one and the same primitive witness rules out a prime Fermat core. Its order
is coprime to the original modulus and avoids every requested small divisor. -/
theorem subprogression_of_minimal_periods
    (forallB : ∀ B : ℕ, ∃ d>max B 1, (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧ obstruction d ∧
      (∀ t : ℕ, t∣d → t<d → ¬obstruction t) ∧
      (∀ p : ℕ, p.Prime → p%6=5 → p∣2^d-1 → orderOf (2:ZMod p)=d))
    (M a B : ℕ) (hm : 0<M) :
    ∃ d>max B 1, M.Coprime d ∧ (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧
      (∀ t : ℕ, t∣d → t<d → ¬obstruction t) ∧
      ∃ p x : ℕ, p.Prime ∧ p%6=5 ∧ orderOf (2:ZMod p)=d ∧
        ∀ j : ℕ, x+M*d*j ≡ a [MOD M] ∧ p∣2^(x+M*d*j)-1 := by
  obtain ⟨d,large,rough,⟨p,hp,res,dv⟩,minimal,ord⟩ := forallB (max M B)
  have co : M.Coprime d := by
    by_contra fail
    obtain ⟨q,qp,qM,qd⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
    exact rough q qp.two_le ((Nat.le_of_dvd hm qM).trans (le_max_left ..)) qd
  obtain ⟨x,hx0,hxa⟩ := Nat.chineseRemainder co a 0
  refine ⟨d,by omega,co,(fun s lo hi => rough s lo (hi.trans (le_max_right ..))),minimal,p,x,hp,res,ord p hp res dv,?_⟩
  intro j
  have dm : d∣M*d*j := dvd_mul_of_dvd_left (dvd_mul_left d M) j
  have mm : M∣M*d*j := dvd_mul_of_dvd_left (dvd_mul_right M d) j
  have x0 : d∣x := Nat.modEq_zero_iff_dvd.mp hxa
  constructor
  · simpa only [Nat.add_zero] using hx0.add (Nat.modEq_zero_iff_dvd.mpr mm)
  · apply divisor_power.mpr
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ord p hp res dv]
    exact dvd_add x0 dm

#print axioms minimal_of_progressions
#print axioms subprogression_of_minimal_periods
end FermatMinimalPeriods
