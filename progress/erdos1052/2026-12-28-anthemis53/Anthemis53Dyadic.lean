import Anthemis53Spare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s : ℕ} {S : Finset ℕ}

theorem ant_bases : ∀ s ∈ crlLabels 53, s%2 = 1 ∧
    3542 ≤ acnWeight s ∧ 4185 * 512 ≤ acnWeight s * 2^yrrLevel s := by
  decide +kernel

#print axioms ant_bases

/-- Bound the dyadic level and the entire remaining odd part of
the exponent, including the base 17 at its lower starting level. -/
theorem ant_range (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) :
    yrrLevel s ≤ padicValNat 2 (n.factorization s) ∧
    padicValNat 2 (n.factorization s) < 28 ∧
    (n.factorization s).divMaxPow 2 < 2^18 := by
  have shape := (scl_equality D large cost).1
  have four := ((trx_complete D large cost).2 at60).1
  have pos := (acn_base D sm).2
  have lo := (padicValNat_dvd_iff_le pos.ne').mp (yrr_level D large shape four sm)
  obtain ⟨_,weight,scaled⟩ := ant_bases s (shape ▸ sm)
  have bound := (single_le_sum (f := fun p => acnWeight p * n.factorization p)
    (fun _ _ => Nat.zero_le _) sm).trans (acn_height D large cost at60)
  refine ⟨lo, ?_, ?_⟩
  · by_contra! high
    have wide := Nat.le_of_dvd pos ((padicValNat_dvd_iff_le pos.ne').mpr high)
    exact (by decide : ¬3542 * 2^28 ≤ 511705088*1024)
      ((Nat.mul_le_mul weight wide).trans bound)
  by_contra! high
  have step := scaled.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two lo))
  have bad := Nat.mul_le_mul step high
  rw [mul_assoc (acnWeight s), Nat.pow_padicValNat_mul_divMaxPow] at bad
  exact (by decide : ¬4185 * 512 * 2^18 ≤ 511705088*1024) (bad.trans bound)

#print axioms ant_range

theorem ant_table : ∀ s ∈ crlLabels 53, ∀ t ∈ Ico (yrrLevel s) 28,
    (angResidue s 8 t + 3)%8 ≠ 0 ∧
    ∀ p ∈ crlLabels 53, (angResidue s (p^2) t + 3)%(p^2) ≠ 0 := by
  decide +kernel

#print axioms ant_table

theorem ant_dyad (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sm : s ∈ S) : angDyad n s ∈ acnPairs n S ∧ antQualifies S (angDyad n s) := by
  have shape := (scl_equality D large cost).1
  have member : s ∈ crlLabels 53 := shape ▸ sm
  obtain ⟨low,pos⟩ := acn_base D sm
  obtain ⟨lo,hi,_⟩ := ant_range D large cost at60 sm
  refine ⟨mem_sigma.mpr ⟨sm,ang_index pos⟩, ?_⟩
  intro q odd eq p pm dv
  have value : acnFactor (angDyad n s) = s^(2^(padicValNat 2 (n.factorization s)))+1 :=
    ang_value (by omega : 1 < s) _
  rw [value] at eq
  have even : 2 ∣ s^(2^(padicValNat 2 (n.factorization s)))+1 := by
    have rem : s^(2^(padicValNat 2 (n.factorization s)))%2 = 1 := by
      rw [Nat.pow_mod, (ant_bases s member).1, one_pow]
      decide
    omega
  have twice := eq.resolve_left fun same => odd (same ▸ even)
  have shift : s^(2^(padicValNat 2 (n.factorization s)))+3 = 2*(q+1) := by omega
  apply ang_nonzero ((ant_table s member _ (mem_Ico.mpr ⟨lo,hi⟩)).2 p (shape ▸ pm))
  rw [shift]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow p (by decide : 2 ≤ 7)).trans dv) 2

#print axioms ant_dyad

noncomputable def antDyads (n : ℕ) (S : Finset ℕ) := S.image (angDyad n)

theorem ant_five (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (antDyads n S).card = 5 ∧ antDyads n S ⊆ acnPairs n S ∧
    ∀ z ∈ antDyads n S, antQualifies S z := by
  constructor
  · have inj : Function.Injective (angDyad n) := fun _ _ eq => congrArg Sigma.fst eq
    rw [antDyads, card_image_of_injective _ inj, (scl_equality D large cost).1]
    decide
  constructor
  · intro z zm
    obtain ⟨s,sm,rfl⟩ := mem_image.mp zm
    exact (ant_dyad D large cost at60 sm).1
  intro z zm
  obtain ⟨s,sm,rfl⟩ := mem_image.mp zm
  exact (ant_dyad D large cost at60 sm).2

#print axioms ant_five

end FiveSeedForest
