import MultiRepeatPairs

/- Adapted from @CataP97's binary seed amplification at upstream commit
6d5a5a9e656fbe7c859f567d49505682a12c40d5. For the odd source, the
quotient is odd even though each successive seed is even. Retaining the
exact order distinguishes towers arising from different starting primes. -/
namespace MultiRepeat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3)
private theorem seed_ne_zero (x p j : ℕ) : (x ^ (p ^ j) + 1) ≠ 0 := Nat.succ_ne_zero _

private theorem seed_mod_three {x : ℕ} (hx : x % 3 = 1) (p j : ℕ) : (x ^ (p ^ j) + 1) % 3 = 2 := by
  rw [Nat.add_mod, Nat.pow_mod, hx]
  simp

theorem seed_dvd_next {x p : ℕ} (hp : Odd p) (j : ℕ) : (x ^ (p ^ j) + 1) ∣ (x ^ (p ^ (j + 1)) + 1) := by
  rw [pow_succ p j, pow_mul]
  simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (x ^ p ^ j) 1 hp

private theorem prime_dvd_all_seeds {x p : ℕ} (hp : Odd p) (hx : p ∣ x + 1) :
    ∀ j, p ∣ (x ^ (p ^ j) + 1) := by
  intro j
  induction j with
  | zero => simpa using hx
  | succ j ih => exact ih.trans (seed_dvd_next hp j)

private theorem quotient_val
    {x p j d r : ℕ} (hp : Odd p) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrDvd : r ∣ (x ^ (p ^ j) + 1)) (hd : (x ^ (p ^ (j + 1)) + 1) = (x ^ (p ^ j) + 1) * d) (hd0 : d ≠ 0) :
    padicValNat r d = padicValNat r p := by
  let : Fact r.Prime := ⟨hr⟩
  have hrNot : ¬r ∣ x ^ (p ^ j) := fun h =>
    hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr (show r ∣ x ^ (p ^ j) + 1 from hrDvd))
  have hlte := padicValNat.pow_add_pow (x := x ^ (p ^ j)) (y := 1)
    (hr.odd_of_ne_two hr2) hrDvd hrNot hp
  simp only [one_pow, ← pow_mul, ← pow_succ] at hlte
  change padicValNat r ((x ^ (p ^ (j + 1)) + 1)) =
    padicValNat r ((x ^ (p ^ j) + 1)) + padicValNat r p at hlte
  rw [hd, padicValNat.mul (seed_ne_zero x p j) hd0] at hlte
  exact Nat.add_left_cancel hlte

private theorem new_exact_order
    {x p j q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hnew : q ∣ (x ^ (p ^ (j + 1)) + 1)) (hold : ¬ q ∣ (x ^ (p ^ j) + 1)) :
    orderOf (-(x:ZMod q)) = p ^ (j + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hpodd := hp.odd_of_ne_two hp2
  have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hnew
  have hb : ¬ (((x ^ (p ^ j) + 1) : ℕ) : ZMod q) = 0 := fun h =>
    hold ((ZMod.natCast_eq_zero_iff _ _).mp h)
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hf hb
  have hF : (-(x : ZMod q)) ^ p ^ (j + 1) = 1 := by
    rw [(hpodd.pow).neg_pow]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hf)
  have hB : ¬ (-(x : ZMod q)) ^ p ^ j = 1 := by
    rw [(hpodd.pow).neg_pow]
    intro he
    exact hb (by rw [neg_eq_iff_eq_neg.mp he, neg_add_cancel])
  exact orderOf_eq_prime_pow hB hF

/-- For every natural base, an odd exponent gives an odd quotient after
dividing x^t+1 by x+1. The recurrence adds x^(2k+1)(x-1). -/
theorem odd_quotient (x : ℕ) {t : ℕ} (ht : Odd t) :
    ∃ w : ℕ, Odd w ∧ x^t+1=(x+1)*w := by
  rcases x with _|x
  · have nz : t≠0 := by have := Nat.odd_iff.mp ht;omega
    exact ⟨1,by decide,by simp [zero_pow nz]⟩
  obtain ⟨k,rfl⟩ := ht
  induction k with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨w,ow,eq⟩ := ih
    let z := (x+1)^(2*k+1)
    have even : Even (z*x) := by
      rcases Nat.even_or_odd x with h|h
      · exact h.mul_left _
      · exact (h.add_one.pow_of_ne_zero (by omega : 2*k+1≠0)).mul_right _
    refine ⟨w+z*x,ow.add_even even,?_⟩
    change (x+1)^(2*(k+1)+1)+1=(x+1+1)*(w+z*x)
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
    change z*(x+1)^2+1=(x+1+1)*(w+z*x)
    change z+1=(x+1+1)*w at eq
    rw [Nat.mul_add,←eq]
    ring

/-- Every exponent stage contributes a new prime congruent to 2 modulo 3.
The new prime also has a controlled multiplicative order. -/
theorem prime_tower
    {x p : ℕ} (hx3 : x % 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hpx : p ∣ x + 1) (j : ℕ) :
    ∃ q, q.Prime ∧ q≠2 ∧ q % 3 = 2 ∧ q ∣ (x ^ (p ^ (j + 1)) + 1) ∧
      ¬ q ∣ (x ^ (p ^ j) + 1) ∧ orderOf (-(x:ZMod q))=p^(j+1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpodd := hp.odd_of_ne_two hp2
  obtain ⟨d, hd⟩ := seed_dvd_next (x := x) hpodd j
  have hd0 : d ≠ 0 := by
    intro h
    exact seed_ne_zero x p (j + 1) (by simpa [h] using hd)
  have hd3 : d % 3 = 1 := by
    have h := congrArg (fun n : ℕ => n % 3) hd
    rw [seed_mod_three hx3, Nat.mul_mod, seed_mod_three hx3] at h
    omega
  have hvd := quotient_val hpodd hp hp2 (prime_dvd_all_seeds hpodd hpx j) hd hd0
  rw [padicValNat_self] at hvd
  obtain ⟨k, hk⟩ := (dvd_iff_padicValNat_ne_zero hd0).mpr (by omega : padicValNat p d ≠ 0)
  have hk3 : k % 3 = 2 := by
    rw [hk, Nat.mul_mod, hp3] at hd3
    omega
  obtain ⟨q, hq, hqk, hq3⟩ := exists_prime_mod3 k hk3
  have hqd : q ∣ d := by rw [hk]; exact dvd_mul_of_dvd_right hqk p
  have hnew : q ∣ (x ^ (p ^ (j + 1)) + 1) := hd.symm ▸ dvd_mul_of_dvd_right hqd _
  have hq2 : q ≠ 2 := by
    intro eq
    obtain ⟨w,ow,hw⟩ := odd_quotient (x^(p^j)) hpodd
    rw [←pow_mul,←pow_succ] at hw
    have same : d=w := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (hd.symm.trans hw)
    exact ow.not_two_dvd_nat (eq ▸ same ▸ hqd)
  have hqne : q ≠ p := by
    intro he
    subst q
    have hpow : p ^ 2 ∣ d := by
      rw [hk, pow_two]
      exact Nat.mul_dvd_mul_left p hqk
    have := (padicValNat_dvd_iff_le hd0).mp hpow
    omega
  have hold : ¬ q ∣ (x ^ (p ^ j) + 1) := by
    intro hc
    let : Fact q.Prime := ⟨hq⟩
    have hval := quotient_val hpodd hq hq2 hc hd hd0
    have hval0 : padicValNat q d ≠ 0 := (dvd_iff_padicValNat_ne_zero hd0).mp hqd
    have hqp : q ∣ p := (dvd_iff_padicValNat_ne_zero hp.ne_zero).mpr (hval ▸ hval0)
    exact hqne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
  exact ⟨q, hq, hq2, hq3, hnew, hold, new_exact_order hp hp2 hq hnew hold⟩


theorem base_order_one {x p : ℕ} (div : p∣x+1) : orderOf (-(x:ZMod p))=1 := by
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at eq
  rw [show -(x:ZMod p)=1 by linear_combination -eq,orderOf_one]

#print axioms prime_tower
end MultiRepeat
