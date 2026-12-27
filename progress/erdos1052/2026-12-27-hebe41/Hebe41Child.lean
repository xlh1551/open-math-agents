import Hebe41Root

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2000

variable {n s j p q : ℕ} {S L : Finset ℕ}

theorem hbe_limit (shape : S = crlLabels 41) (num : L.card ≤ 82)
    (nonzero : ∀ p ∈ L, 0 < p)
    (small : ∀ p ∈ L \ S, p < 2^20) : 4 * (∏ p ∈ L, p) < 11^512 := by
  have sub : L ⊆ S ∪ (L \ S) := by
    intro p pm
    by_cases sm : p ∈ S
    · exact mem_union.mpr (Or.inl sm)
    exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨pm, sm⟩))
  have count := (card_le_card (show L \ S ⊆ L from sdiff_subset)).trans num
  have div := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub
  rw [prod_union (disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h))] at div
  have pos : 0 < ∏ p ∈ S, p := by rw [shape]; decide
  have z : 0 < ∏ p ∈ L \ S, p := prod_pos fun p h => nonzero p (mem_sdiff.mp h).1
  have upper : (∏ p ∈ L \ S, p) ≤ (2^20)^82 := calc
    _ ≤ ∏ _p ∈ L \ S, (2:ℕ)^20 := prod_le_prod' (fun p pm => (small p pm).le)
    _ = (2^20)^(L \ S).card := prod_const _
    _ ≤ (2^20)^82 := Nat.pow_le_pow_right (by positivity) count
  have le := (Nat.le_of_dvd (Nat.mul_pos pos z) div).trans
    (Nat.mul_le_mul_left _ upper)
  apply (Nat.mul_le_mul_left 4 le).trans_lt
  rw [shape]
  decide +kernel

/-- In the singleton case, the next shift supplies another large ordinary
prime. Its repeated labels each contribute at most one copy. -/
theorem hbe_child (D : Data n S) (shape : S = crlLabels 41)
    (cost : oddCost S (sourceForest n S 2) ≤ 13)
    (sm : s ∈ S) (lo : hbeMin s ≤ j) (hi : j < 89)
    (qm : q ∈ eucBig n S 20) (eq : s^(2^j)+1 = 2*q) :
    ∃ p ∈ eucBig n S 20, p ≠ q ∧ p ∣ crdPower n q+1 := by
  obtain ⟨qo, out⟩ := mem_sdiff.mp (mem_filter.mp qm).1
  obtain ⟨simple, pr, _⟩ := crl_plain D qo out
  obtain ⟨rem, no⟩ := hbe_shift (shape ▸ sm) lo hi
  have twice : s^(2^j)+3 = 2*(q+1) := by omega
  have square (p : ℕ) (pm : p ∈ S) (dv : p^2 ∣ q+1) : False := by
    apply no p (shape ▸ pm)
    rw [twice]
    exact dvd_mul_of_dvd_right dv _
  let L := hbeFactors n S (q+1)
  have cover : q+1 ∣ 2 * ∏ p ∈ L, p :=
    hbe_factors D qo (by rw [simple]) (by omega) square
  have count : L.card ≤ 82 :=
    (card_le_card (show L ⊆ crdOutside n S from filter_subset _ _)).trans (hbe_count D cost)
  by_contra! bad
  have small (p : ℕ) (pm : p ∈ L \ S) : p < 2^20 := by
    obtain ⟨hit, miss⟩ := mem_sdiff.mp pm
    obtain ⟨po, dv⟩ := mem_filter.mp hit
    have ne : p ≠ q := by
      rintro rfl
      exact pr.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr dv)
    exact lt_of_not_ge fun le => bad p (mem_filter.mpr ⟨mem_sdiff.mpr ⟨po,miss⟩, le⟩) ne
      (by rw [simple]; exact dv)
  have nonzero (p : ℕ) (pm : p ∈ L) :=
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp pm).1).1).pos
  have bound := (hbe_limit shape count nonzero small).trans_le (hbe_size (shape ▸ sm) lo)
  have lower := Nat.le_of_dvd (Nat.mul_pos Nat.zero_lt_two (hbe_pos n S (q+1))) cover
  change q+1 ≤ 2 * ∏ p ∈ L, p at lower
  omega

noncomputable def hbeBand (n : ℕ) (S : Finset ℕ) (s : ℕ) : Finset ℕ :=
  (eucBig n S 20).filter fun p => p ∣ crdPower n s+1 ∨
    ∃ q ∈ eucBig n S 20, q ∣ crdPower n s+1 ∧ p ∣ crdPower n q+1

theorem hbe_two (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) (cost : oddCost S (sourceForest n S 2) ≤ 13)
    (sm : s ∈ S) : 2 ≤ (hbeBand n S s).card := by
  obtain ⟨j, lo, hi, dv⟩ := hbe_range D large shape cost sm
  obtain ⟨q, qm, hit, rest⟩ := hbe_root D large shape sm lo hi dv
  have first : q ∈ hbeBand n S s := mem_filter.mpr ⟨qm, Or.inl hit⟩
  have other : ∃ p ∈ hbeBand n S s, p ≠ q := by
    rcases rest with eq|⟨p, pm, ne, pd⟩
    · obtain ⟨p, pm, ne, pd⟩ := hbe_child D shape cost sm lo hi qm eq
      exact ⟨p, mem_filter.mpr ⟨pm, Or.inr ⟨q, qm, hit, pd⟩⟩, ne⟩
    exact ⟨p, mem_filter.mpr ⟨pm, Or.inl pd⟩, ne⟩
  obtain ⟨p, pm, ne⟩ := other
  have le := card_le_card (insert_subset pm (singleton_subset_iff.mpr first))
  simpa [ne] using le

#print axioms hbe_limit
#print axioms hbe_child
#print axioms hbe_two

end FiveSeedForest
