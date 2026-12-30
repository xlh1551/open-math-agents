import Acanthus53Supply

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

variable {n a q : ℕ} {S : Finset ℕ} {x y : Σ _s : ℕ, ℕ}

theorem acn_unique (D : Data n S) (qm : q ∈ crdOutside n S \ S)
    (xm : x ∈ acnPairs n S) (ym : y ∈ acnPairs n S)
    (dx : q ∣ acnFactor x) (dy : q ∣ acnFactor y) : x = y := by
  by_contra diff
  have sub : ({x,y} : Finset (Σ _s : ℕ, ℕ)) ⊆ acnPairs n S :=
    insert_subset xm (singleton_subset_iff.mpr ym)
  apply acn_once D qm
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ acnFactor sub)
  rw [prod_insert (by simpa using diff), prod_singleton, sq]
  exact mul_dvd_mul dx dy

/-- Pick one odd prime from each factor. Squarefreeness on the ordinary
part makes the resulting map injective, including across different bases. -/
theorem acn_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) :
    (acnPairs n S).card ≤ ((crdOutside n S \ S).filter (yrrRoot n S)).card := by
  choose! f mem root hit using fun z (zm : z ∈ acnPairs n S) => acn_supply D large shape zm
  apply card_le_card_of_injOn f
  · exact fun z m => mem_filter.mpr ⟨mem z m, root z m⟩
  intro x xm y ym same
  have first := hit x xm
  rw [same] at first
  exact acn_unique D (mem y ym) xm ym first (hit y ym)

/-- Doubling adds one layer of divisors, in bijection with the divisors
of the odd part of the exponent. -/
theorem acn_card (ha : 0 < a) :
    (acnIndices a).card = (a.divMaxPow 2).divisors.card := by
  let u := a.divMaxPow 2
  let k := padicValNat 2 a
  have co : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_divMaxPow (by decide) ha.ne')
  have low : 2^k*u = a := Nat.pow_padicValNat_mul_divMaxPow 2 a
  have high : 2^(k+1)*u = 2*a := by rw [pow_succ', mul_assoc, low]
  have count (j : ℕ) : (2^j*u).divisors.card = (j+1)*u.divisors.card := by
    rw [(co.pow_left j).card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two, card_map, card_range]
  have left := count (k+1)
  have right := count k
  rw [high] at left
  rw [low] at right
  rw [acnIndices, card_sdiff_of_subset (Nat.divisors_subset_of_dvd (by positivity)
    (dvd_mul_left a 2)), left, right, Nat.succ_mul, Nat.add_sub_cancel_left]

#print axioms acn_unique
#print axioms acn_count
#print axioms acn_card

end FiveSeedForest
