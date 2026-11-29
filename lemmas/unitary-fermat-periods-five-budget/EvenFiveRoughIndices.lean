import EvenFiveMersenneRestriction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Data.Nat.Factorial.Basic
namespace EvenFiveSource

/-- Every prime that is -1 modulo 24 produces an obstructing index and all
its multiples. Two is a quadratic residue, so its order divides (p-1)/2. -/
theorem forbidden_half_prime {p r : ℕ} (hp : p.Prime) (res : p%24=23)
    (hd : (p-1)/2∣r) : p∣2^r-1 ∧ p%6=5 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hs : IsSquare (2 : ZMod p) := by
    rw [FiniteField.isSquare_two_iff, ZMod.card]
    omega
  obtain ⟨x,hx⟩ := hs
  have hz : (2 : ZMod p)≠0 := by
    change ((2:ℕ) : ZMod p)≠0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) h)
  have hn : x≠0 := by intro h; simp [h] at hx; exact hz hx
  have half : (2 : ZMod p)^((p-1)/2)=1 := by
    rw [hx, ←pow_two, ←pow_mul, show 2*((p-1)/2)=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hn
  have ord := (orderOf_dvd_of_pow_eq_one half).trans hd
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.two_pow_pos r)]
    push_cast
    exact sub_eq_zero.mpr (orderOf_dvd_iff_pow_eq_one.mp ord)
  · omega

/-- The universal divisor condition on the Mersenne number excludes this
index independently of any factorization of the associated Fermat number. -/
theorem excludes_half_prime {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (hp : p.Prime) (res : p%24=23) (hd : (p-1)/2∣(padicValNat 2 n).factorization 2) :
    ¬(2^(2^((padicValNat 2 n).factorization 2))+1).Prime := by
  intro fp
  obtain ⟨divis,modulus⟩ := forbidden_half_prime hp res hd
  have := mersenne_divisors h hs four fp divis
  omega

/-- The Dirichlet progression input is explicit so the arithmetic can be
checked independently of the analytic proof of primes in progressions. -/
theorem rough_obstructions_of_primes_in_progressions
    (primesInAP : ∀ (n : ℕ) {q a : ℕ}, q≠0 → a.Coprime q →
      ∃ p > n, p.Prime ∧ p ≡ a [MOD q]) (B N : ℕ) :
    ∃ r>N, (∀ d : ℕ, 2≤d → d≤B → ¬d∣r) ∧ ∃ p : ℕ, p.Prime ∧ p%6=5 ∧ p∣2^r-1 := by
  let M := 24*B.factorial
  have pos := Nat.factorial_pos B
  have high : 1≤M := by dsimp [M]; omega
  have co : (M-1).Coprime M := by
    conv_rhs => rw [← Nat.sub_add_cancel high]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨p,large,hp,prog⟩ := primesInAP (2*N+3) (by omega : M≠0) co
  have hmod := prog.add_right 1
  rw [Nat.sub_add_cancel high] at hmod
  have dv : M∣p+1 := Nat.modEq_zero_iff_dvd.mp (by simpa [Nat.ModEq] using hmod)
  obtain ⟨k,hk⟩ := dv
  let r := (p-1)/2
  have eq : p+1=24*(B.factorial*k) := by simpa only [M,Nat.mul_assoc] using hk
  have res : p%24=23 := by omega
  have re : r+1=12*(B.factorial*k) := by dsimp [r]; omega
  refine ⟨r,by dsimp [r]; omega,?_,?_⟩
  · intro d dl du dr
    have df := Nat.dvd_factorial (by omega : 0<d) du
    have dn : d∣r+1 := re ▸ (df.trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
    have one := (Nat.dvd_add_right dr).mp dn
    have := Nat.le_of_dvd (by decide : 0<1) one
    omega
  · obtain ⟨dv,red⟩ := forbidden_half_prime hp res (dvd_refl r)
    exact ⟨p,hp,red,dv⟩

#print axioms forbidden_half_prime
#print axioms excludes_half_prime
#print axioms rough_obstructions_of_primes_in_progressions
end EvenFiveSource
