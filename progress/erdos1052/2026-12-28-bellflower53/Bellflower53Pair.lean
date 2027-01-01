import Bellflower53Factor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s t k l u : ℕ} {S : Finset ℕ}

/-- The largest second exponent allowed by the weighted height. -/
def bflCap (s t k : ℕ) : ℕ := 511705088 * 1024 / (acnWeight s * 2^t * k^2)

def bflPrimes (s t : ℕ) : Finset ℕ :=
  (Ico 3 64).filter fun k => k < bflCap s t k ∧ k.Prime

/-- The finite test may include composite second exponents. The second
exponent occurs in powers of both X and X^k, which share the periods of X. -/
def bflTest : Prop :=
  ∀ s ∈ crlLabels 53, ∀ t ∈ Ico (yrrLevel s) 28, ∀ k ∈ bflPrimes s t,
    ∀ p ∈ crlLabels 53, ∀ l : ℕ, k < l → l ≤ bflCap s t k → ¬p^7 ∣
      (((s^(2^t))^k)^l+1)*(s^(2^t)+1) + ((s^(2^t))^k+1)*((s^(2^t))^l+1)

/-- The fixed bit widths for the two modular powers suffice in every row. -/
theorem bfl_bits (sm : s ∈ crlLabels 53) (tm : t ∈ Ico (yrrLevel s) 28)
    (km : k ∈ bflPrimes s t) : k < 2^6 ∧ bflCap s t k < 2^15 := by
  obtain ⟨low,hi⟩ := mem_Ico.mp (mem_filter.mp km).1
  have scaled := (ant_bases s sm).2.2.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two (mem_Ico.mp tm).1))
  have den := Nat.mul_le_mul scaled (Nat.pow_le_pow_left low 2)
  have pos : 0 < acnWeight s * 2^t * k^2 :=
    lt_of_lt_of_le (by decide : 0 < 4185 * 512 * 3^2) den
  refine ⟨hi,(Nat.div_lt_iff_lt_mul pos).mpr ?_⟩
  exact lt_of_lt_of_le (by decide : 511705088 * 1024 < 2^15 * (4185 * 512 * 3^2))
    (Nat.mul_le_mul_left _ den)

#print axioms bfl_bits

/-- Only the product k*l has to divide the odd part. The extra k
in the height comparison is used solely as a numerical lower bound. -/
theorem bfl_range (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) (pk : k.Prime) (lt : k < l) (odd : ¬2 ∣ k*l)
    (cap : k^2*l ≤ bgnOdd n s) :
    k ∈ bflPrimes s (padicValNat 2 (n.factorization s)) ∧
      l ≤ bflCap s (padicValNat 2 (n.factorization s)) k := by
  have low : 3 ≤ k := by
    have diff : k ≠ 2 := by
      intro eq
      exact odd (by rw [eq]; exact dvd_mul_right _ _)
    have two := pk.two_le
    omega
  have hi : k < 64 := by
    by_contra! bad
    have wide := Nat.mul_le_mul (Nat.pow_le_pow_left bad 2) (bad.trans lt.le)
    exact (by decide : ¬(64:ℕ)^2*64 < 2^18)
      ((wide.trans cap).trans_lt (ant_range D large cost at60 sm).2.2)
  have shape := (scl_equality D large cost).1
  have weight : 0 < acnWeight s :=
    lt_of_lt_of_le (by decide : 0 < 3542) (ant_bases s (shape ▸ sm)).2.1
  have bound := (single_le_sum (f := fun p => acnWeight p * n.factorization p)
    (fun _ _ => Nat.zero_le _) sm).trans (acn_height D large cost at60)
  have width : l ≤ bflCap s (padicValNat 2 (n.factorization s)) k := by
    unfold bflCap
    apply (Nat.le_div_iff_mul_le (by positivity :
      0 < acnWeight s * 2^(padicValNat 2 (n.factorization s)) * k^2)).mpr
    rw [mul_comm l,mul_assoc _ (k^2)]
    apply (Nat.mul_le_mul_left _ cap).trans
    rwa [bgnOdd,mul_assoc,Nat.pow_padicValNat_mul_divMaxPow]
  exact ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨low,hi⟩,lt.trans_le width,pk⟩,width⟩

#print axioms bfl_range

/-- Each semiprime that meets the height comparison supplies a qualifying
index different from a dyadic index. -/
theorem bfl_pair (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : bflTest) (sm : s ∈ S) (pk : k.Prime) (pl : l.Prime)
    (lt : k < l) (dv : k*l ∣ bgnOdd n s) (cap : k^2*l ≤ bgnOdd n s) :
    axpPair n s (k*l) ∈ antOther n S := by
  obtain ⟨hs,pos⟩ := acn_base D sm
  have shape := (scl_equality D large cost).1
  have odd : ¬2 ∣ k*l := fun two => Nat.not_dvd_divMaxPow (by decide : 1 < 2)
    pos.ne' (two.trans dv)
  have lo : 1 ≤ padicValNat 2 (n.factorization s) :=
    (padicValNat_dvd_iff_le pos.ne').mp (by rw [pow_one]; exact cst_even D sm)
  have ne : k*l ≠ 1 := (pl.one_lt.trans (lt_mul_of_one_lt_left pl.pos pk.one_lt)).ne'
  obtain ⟨bot,top,_⟩ := ant_range D large cost at60 sm
  obtain ⟨km,width⟩ := bfl_range D large cost at60 sm pk lt odd cap
  refine mem_filter.mpr ⟨axp_pair D sm dv ne,bfl_qualify (by omega : 1 < s)
    (ant_bases s (shape ▸ sm)).1 pk pl lt odd lo ?_⟩
  intro p pm
  exact test s (shape ▸ sm) _ (mem_Ico.mpr ⟨bot,top⟩) k km p (shape ▸ pm) l lt width

#print axioms bfl_pair

theorem bfl_two (pk : k.Prime) (pl : l.Prime) (lt : k < l) :
    bgnMass (k*l) = 2 := by
  have miss : k ∉ ({l} : Finset ℕ) := by simpa only [mem_singleton] using lt.ne
  rw [bgnMass,Nat.primeFactors_mul pk.ne_zero pl.ne_zero,pk.primeFactors,
    pl.primeFactors,singleton_union,sum_insert miss,sum_singleton,
    Nat.factorization_mul pk.ne_zero pl.ne_zero]
  simp [pk.factorization,pl.factorization,lt.ne,lt.ne']

#print axioms bfl_two

/-- If the odd part has mass at least three, pairing its least prime
with any other prime leaves a cofactor at least as large as the least prime. -/
theorem bfl_minimum (many : 3 ≤ bgnMass u) (lm : l ∈ u.primeFactors.erase u.minFac) :
    u.minFac.Prime ∧ l.Prime ∧ u.minFac < l ∧ u.minFac*l ∣ u ∧ u.minFac^2*l ≤ u := by
  obtain ⟨ne,mem⟩ := mem_erase.mp lm
  obtain ⟨pl,ld,nz⟩ := Nat.mem_primeFactors.mp mem
  have gt := pl.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) ld)
  have pk := Nat.minFac_prime gt.ne'
  have lt := Nat.lt_of_le_of_ne (Nat.minFac_le_of_dvd pl.two_le ld) ne.symm
  have dv := Nat.Prime.dvd_mul_of_dvd_ne ne.symm pk pl (Nat.minFac_dvd u) ld
  refine ⟨pk,pl,lt,dv,?_⟩
  obtain ⟨a,ha⟩ := dv
  have nonzero : a ≠ 0 := by
    intro zero
    exact nz (ha.trans (by rw [zero,mul_zero]))
  have nonunit : a ≠ 1 := by
    intro one
    rw [one,mul_one] at ha
    rw [ha,bfl_two pk pl lt] at many
    omega
  have ad : a ∣ u := by rw [ha]; exact dvd_mul_left _ _
  have le := Nat.minFac_le_of_dvd (by omega : 2 ≤ a) ad
  calc
    u.minFac^2*l = (u.minFac*l)*u.minFac := by rw [pow_two]; ac_rfl
    _ ≤ (u.minFac*l)*a := Nat.mul_le_mul_left _ le
    _ = u := ha.symm

#print axioms bfl_minimum

end FiveSeedForest
