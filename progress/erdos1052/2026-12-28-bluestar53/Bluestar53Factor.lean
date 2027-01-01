import Bluestar53Count

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {s t k l u : ℕ} {S : Finset ℕ}

/-- Factoring out a k from a divisor leaves a divisor of k*l.
Only the square and the full product are new. -/
theorem bst_divisors (pk : k.Prime) (pl : l.Prime) :
    (k^2*l).divisors = insert (k^2*l) (insert (k^2) (k*l).divisors) := by
  have eq : k^2*l = k*(k*l) := by rw [pow_two,mul_assoc]
  have nz := mul_ne_zero pk.ne_zero pl.ne_zero
  ext d
  simp only [mem_insert,Nat.mem_divisors]
  constructor
  · rintro ⟨dv,_⟩
    rw [eq] at dv
    by_cases hit : k ∣ d
    · obtain ⟨a,rfl⟩ := hit
      have am : a ∈ (k*l).divisors :=
        Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left pk.pos dv,nz⟩
      rw [bfl_divisors pk pl] at am
      simp only [mem_insert,mem_singleton] at am
      rcases am with rfl|rfl|rfl|rfl
      · exact Or.inl eq.symm
      · exact Or.inr (Or.inl (pow_two _).symm)
      · exact Or.inr (Or.inr ⟨dvd_refl _,nz⟩)
      · rw [mul_one]
        exact Or.inr (Or.inr ⟨dvd_mul_right _ _,nz⟩)
    exact Or.inr (Or.inr ⟨(pk.coprime_iff_not_dvd.mpr hit).symm.dvd_of_dvd_mul_left dv,nz⟩)
  intro hm
  refine ⟨?_,mul_ne_zero (pow_ne_zero _ pk.ne_zero) pl.ne_zero⟩
  rcases hm with rfl|rfl|⟨dv,_⟩
  · exact dvd_refl _
  · exact dvd_mul_right _ _
  · rw [eq]
    exact dvd_mul_of_dvd_right dv _

#print axioms bst_divisors

theorem bst_row (hs : 1 < s) (odd : ¬2 ∣ u) (t : ℕ) :
    (∏ d ∈ u.divisors, acnValue s (2^(t+1)*d)) = (s^(2^t))^u+1 := by
  have pos : 0 < u := Nat.pos_of_ne_zero fun eq => odd (by rw [eq]; exact dvd_zero _)
  have inj : Function.Injective (fun d : ℕ => 2^(t+1)*d) :=
    fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by positivity) eq
  have prod := acn_product hs (by positivity : 0 < 2^t*u)
  rw [←axp_row t odd,prod_image inj.injOn,pow_mul s] at prod
  exact prod

#print axioms bst_row

/-- Remove all factors coming from k*l at once. No ordering of the two
primes is used, so the squared prime can also be the larger one. -/
theorem bst_product (hs : 1 < s) (pk : k.Prime) (pl : l.Prime)
    (ne : k ≠ l) (odd : ¬2 ∣ k^2*l) (t : ℕ) :
    acnValue s (2^(t+1)*(k^2*l)) *
      (acnValue s (2^(t+1)*k^2) * (((s^(2^t))^k)^l+1)) =
        (((s^(2^t))^k)^k)^l+1 := by
  have eq : k^2*l = k*(k*l) := by rw [pow_two,mul_assoc]
  have part : k*l ∣ k^2*l := by rw [eq]; exact dvd_mul_left _ _
  have first : k^2*l ∉ insert (k^2) (k*l).divisors := by
    intro m
    rcases mem_insert.mp m with same|old
    · exact (lt_mul_of_one_lt_right (pow_pos pk.pos 2) pl.one_lt).ne same.symm
    have strict := lt_mul_of_one_lt_left (Nat.mul_pos pk.pos pl.pos) pk.one_lt
    rw [←eq] at strict
    exact strict.not_ge (Nat.le_of_dvd (Nat.mul_pos pk.pos pl.pos) (Nat.dvd_of_mem_divisors old))
  have second : k^2 ∉ (k*l).divisors := by
    intro m
    have dv := Nat.dvd_of_mem_divisors m
    rw [pow_two] at dv
    exact ne ((Nat.prime_dvd_prime_iff_eq pk pl).mp (Nat.dvd_of_mul_dvd_mul_left pk.pos dv))
  have shift : (s^(2^t))^(k^2) = ((s^(2^t))^k)^k := by rw [pow_two,pow_mul]
  have prod := bst_row hs odd t
  rw [bst_divisors pk pl,prod_insert first,prod_insert second,
    bst_row hs (fun dv => odd (dv.trans part)) t,pow_mul _ (k^2) l,pow_mul _ k l,shift] at prod
  exact prod

#print axioms bst_product

theorem bst_factor (hs : 1 < s) (pk : k.Prime) (pl : l.Prime)
    (ne : k ≠ l) (odd : ¬2 ∣ k^2*l) (t : ℕ) :
    acnValue s (2^(t+1)*(k^2*l)) *
      ((((s^(2^t))^k)^k+1)*(((s^(2^t))^k)^l+1)) =
        ((((s^(2^t))^k)^k)^l+1)*((s^(2^t))^k+1) := by
  have ok : ¬2 ∣ k := fun dv =>
    odd (dvd_mul_of_dvd_left (dv.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))) _)
  have shift : (s^(2^t))^(k^2) = ((s^(2^t))^k)^k := by rw [pow_two,pow_mul]
  have extra := axp_factor hs pk ok t 1
  rw [pow_one,show (1:ℕ)+1 = 2 by decide,shift] at extra
  rw [←bst_product hs pk pl ne odd t,←extra]
  ac_rfl

#print axioms bst_factor

theorem bst_odd (hs : 1 < s) (base : s%2 = 1) (pk : k.Prime) (pl : l.Prime)
    (ne : k ≠ l) (odd : ¬2 ∣ k^2*l) (lo : 1 ≤ t) :
    ¬2 ∣ acnValue s (2^(t+1)*(k^2*l)) := by
  have even : 2 ∣ ((s^(2^t))^k)^l+1 := by
    have rem : ((s^(2^t))^k)^l%2 = 1 := by
      rw [←pow_mul,←pow_mul,Nat.pow_mod,base,one_pow]
      decide
    omega
  intro two
  have four : 4 ∣ acnValue s (2^(t+1)*(k^2*l)) *
      (acnValue s (2^(t+1)*k^2) * (((s^(2^t))^k)^l+1)) :=
    mul_dvd_mul two (dvd_mul_of_dvd_right even _)
  rw [bst_product hs pk pl ne odd t,←pow_mul,←pow_mul,←pow_mul] at four
  exact acn_four s (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : t ≠ 0)) _) four

#print axioms bst_odd

theorem bst_qualify (hs : 1 < s) (base : s%2 = 1) (pk : k.Prime) (pl : l.Prime)
    (ne : k ≠ l) (odd : ¬2 ∣ k^2*l) (lo : 1 ≤ t)
    (test : ∀ p ∈ S, ¬p^7 ∣ bflEval ((s^(2^t))^k) (((s^(2^t))^k)^k) l) :
    antQualifies S ⟨s,2^(t+1)*(k^2*l)⟩ := by
  intro q _ alt p pm dv
  change acnValue s (2^(t+1)*(k^2*l)) = q ∨ acnValue s (2^(t+1)*(k^2*l)) = 2*q at alt
  have eq := alt.resolve_right fun twice => bst_odd hs base pk pl ne odd lo
    (by rw [twice]; exact dvd_mul_right _ _)
  apply test p pm
  unfold bflEval
  rw [←bst_factor hs pk pl ne odd t,eq,←add_one_mul]
  exact dvd_mul_of_dvd_left dv _

#print axioms bst_qualify

end FiveSeedForest
