import DeutziaTerminals

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p : ℕ} {S J U V : Finset ℕ} {b : Bool}

noncomputable def deuBig (n : ℕ) (S : Finset ℕ) :=
  (crdOutside n S \ S).filter fun q => 58000 ≤ q

theorem deu_sub (D : Data n S) (b : Bool) :
    cynH S b ∪ deuBig n S ⊆ crdOutside n S :=
  union_subset ((cyn_sub S b).trans (crd_cover D))
    fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1

theorem deu_small (n : ℕ) (S : Finset ℕ) (b : Bool) :
    let J := crdOutside n S \ (cynH S b ∪ deuBig n S)
    ∀ q, q ∈ J \ S ↔ q ∈ crdOutside n S ∧ q ∉ S ∧ q < 58000 := by
  intro J q
  constructor
  · intro h
    obtain ⟨m, away⟩ := mem_sdiff.mp h
    obtain ⟨po, miss⟩ := mem_sdiff.mp m
    exact ⟨po, away, lt_of_not_ge fun high => miss
      (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨po, away⟩, high⟩)))⟩
  rintro ⟨po, away, lo⟩
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨po, ?_⟩, away⟩
  intro h
  rcases mem_union.mp h with sm|big
  · exact away (cyn_sub S b sm)
  exact lo.not_ge (mem_filter.mp big).2

theorem deu_repeated (ha : b = true ↔ n.factorization 11 = 2)
    (h : p ∈ crdOutside n S \ (cynH S b ∪ deuBig n S)) (sm : p ∈ S) :
    p = 11 ∧ crdPower n p = 121 := by
  have miss : p ∉ cynH S b := fun m => (mem_sdiff.mp h).2 (mem_union.mpr (Or.inl m))
  unfold cynH at miss
  split_ifs at miss with on
  · have eq : p = 11 := by
      by_contra ne
      exact miss (mem_erase.mpr ⟨ne, sm⟩)
    exact ⟨eq, by rw [eq, crdPower, ha.mp on]; decide⟩
  exact (miss sm).elim

/-- Cancel a distinct child for each nonterminal. The number of uncancelled
ordinary factors is exactly the terminal count, even when some vertices
have more than one child. -/
theorem deu_children (D : Data n S)
    (mem : ∀ q, q ∈ V ↔ q ∈ crdOutside n S ∧ q ∉ S ∧ q < 58000)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62)
    (sub : V ⊆ J) (size : (J \ V).card ≤ 1) :
    ∃ Y ⊆ J, (J \ Y).card ≤ 34 ∧
      (∏ q ∈ Y, crdPower n q) ∣ ∏ q ∈ J, (crdPower n q+1) := by
  let R := arn_terminals V
  let I := V \ R
  have below : I ⊆ V := sdiff_subset
  have leaves : R ⊆ V := filter_subset _ _
  have plain (q : ℕ) (qm : q ∈ V) : crdPower n q = q :=
    (crl_plain D ((mem q).mp qm).1 ((mem q).mp qm).2.1).1
  obtain ⟨f, inj, spec⟩ := chr_injection D (deu_closed D mem).1
  have inc : I.image f ⊆ J := by
    intro p pm
    obtain ⟨q, qm, rfl⟩ := mem_image.mp pm
    exact sub (spec q qm).1
  refine ⟨I.image f, inc, ?_, ?_⟩
  · have count : R.card ≤ 33 := deu_terminals D mem cap
    have first := card_sdiff_add_card_eq_card sub
    have second : I.card + R.card = V.card := card_sdiff_add_card_eq_card leaves
    have third := card_sdiff_add_card_eq_card inc
    rw [card_image_of_injOn inj] at third
    change (J \ I.image f).card + I.card = J.card at third
    omega
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun q => crdPower n q+1) (below.trans sub))
  rw [prod_image inj]
  apply prod_dvd_prod_of_dvd
  intro q qm
  rw [plain _ (spec q qm).1, plain _ (below qm)]
  exact (spec q qm).2.1

theorem deu_reduce (D : Data n S) (sub : U ⊆ crdOutside n S)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62)
    (low : ∀ p ∈ crdOutside n S \ U, crdPower n p ≤ 58000)
    (cancel : ∃ Y ⊆ crdOutside n S \ U, ((crdOutside n S \ U) \ Y).card ≤ 34 ∧
      (∏ q ∈ Y, crdPower n q) ∣ ∏ q ∈ crdOutside n S \ U, (crdPower n q+1)) :
    ∃ A B : ℕ, 0 < B ∧ B ≤ 2^610 ∧
      A * (∏ p ∈ U, (crdPower n p+1)) = B * ∏ p ∈ U, crdPower n p := by
  let J := crdOutside n S \ U
  let x := crdPower n
  let T := sourceForest n S 2
  let m := padicValNat 2 n+1-charge T 2
  obtain ⟨Y, inc, few, a, eq⟩ := cancel
  have pos (p : ℕ) (pm : p ∈ J) : 0 < x p := crd_pos n (mem_sdiff.mp pm).1
  have lim : (∏ q ∈ J \ Y, x q) ≤ 58000^34 := calc
    _ ≤ ∏ _q ∈ J \ Y, (58000:ℕ) := prod_le_prod' fun _ h => low _ (mem_sdiff.mp h).1
    _ = 58000^(J \ Y).card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) few
  refine ⟨aubOdd S T * a, 2^m * ∏ q ∈ J \ Y, x q,
    Nat.mul_pos (Nat.two_pow_pos m) (prod_pos fun _ h => pos _ (mem_sdiff.mp h).1),
    (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two cap) lim).trans (by decide), ?_⟩
  have split : aubOdd S T * (∏ p ∈ J, (x p+1)) * (∏ p ∈ U, (x p+1)) =
      2^m * (∏ p ∈ J, x p) * ∏ p ∈ U, x p := by
    rw [mul_assoc, mul_assoc (2^m), prod_sdiff sub, prod_sdiff sub]
    exact (crd_range D).2.2.2
  change (∏ p ∈ J, (x p+1)) = (∏ p ∈ Y, x p) * a at eq
  rw [eq, ←prod_sdiff (f := x) inc] at split
  apply Nat.eq_of_mul_eq_mul_left (show 0 < ∏ p ∈ Y, x p from prod_pos fun p h => pos p (inc h))
  change (∏ p ∈ Y, x p) * (aubOdd S T * a * (∏ p ∈ U, (x p+1))) =
    (∏ p ∈ Y, x p) * (2^m * (∏ p ∈ J \ Y, x p) * ∏ p ∈ U, x p)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using split

theorem deu_coeff (D : Data n S) (ha : b = true ↔ n.factorization 11 = 2)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62) :
    let U := cynH S b ∪ deuBig n S
    ∃ A B : ℕ, 0 < B ∧ B ≤ 2^610 ∧
      A * (∏ p ∈ U, (crdPower n p+1)) = B * ∏ p ∈ U, crdPower n p := by
  intro U
  let J := crdOutside n S \ U
  let V := J \ S
  have mem : ∀ q, q ∈ V ↔ q ∈ crdOutside n S ∧ q ∉ S ∧ q < 58000 := deu_small n S b
  have extra : J \ V ⊆ {11} := by
    intro p pm
    obtain ⟨h, miss⟩ := mem_sdiff.mp pm
    have sm : p ∈ S := by
      by_contra out
      exact miss (mem_sdiff.mpr ⟨h, out⟩)
    exact mem_singleton.mpr (deu_repeated ha h sm).1
  have few := (card_le_card extra).trans (by decide : ({11} : Finset ℕ).card ≤ 1)
  apply deu_reduce D (deu_sub D b) cap _ (deu_children D mem cap sdiff_subset few)
  intro p pm
  by_cases sm : p ∈ S
  · rw [(deu_repeated ha pm sm).2]
    decide
  have small := (mem p).mp (mem_sdiff.mpr ⟨pm, sm⟩)
  rw [(crl_plain D small.1 sm).1]
  exact small.2.2.le

#print axioms deu_sub
#print axioms deu_small
#print axioms deu_repeated
#print axioms deu_children
#print axioms deu_reduce
#print axioms deu_coeff

end FiveSeedForest
