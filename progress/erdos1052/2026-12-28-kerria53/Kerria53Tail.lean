import Kerria53Denominator

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n A B j k h L R : ℕ} {S H P X Z : Finset ℕ} {b : Bool}

/-- Move Z from the remaining ordinary primes into the integer coefficients.
The new right coefficient is exactly B times the product of Z. -/
theorem kdn_move (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (inc : H ⊆ S) (core : {17,19,53,79} ⊆ H)
    (sub : P ⊆ crdOutside n S \ S) (bp : 0 < B)
    (eq : A * (∏ p ∈ H ∪ P, (crdPower n p+1)) = B * ∏ p ∈ H ∪ P, crdPower n p)
    (sz : Z ⊆ P) (cap : B * (∏ p ∈ Z, p) ≤ 2^h) (fit : kdnFits h k) :
    k < (P \ Z).card := by
  let x := crdPower n
  have away : Disjoint H Z := disjoint_left.mpr fun _ hm zm =>
    (mem_sdiff.mp (sub (sz zm))).2 (inc hm)
  have diff : (H ∪ P) \ Z = H ∪ (P \ Z) := by
    ext p
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.imp_right fun pm => ⟨pm,h.2⟩, fun h =>
      h.elim (fun m => ⟨Or.inl m, disjoint_left.mp away m⟩) fun m => ⟨Or.inr m.1, m.2⟩⟩
  have allsub : Z ⊆ H ∪ P := sz.trans subset_union_right
  have plain : (∏ p ∈ Z, x p) = ∏ p ∈ Z, p := by
    apply prod_congr rfl
    intro p pm
    obtain ⟨po, out⟩ := mem_sdiff.mp (sub (sz pm))
    exact (crl_plain D po out).1
  have pos : 0 < B * ∏ p ∈ Z, x p := Nat.mul_pos bp (prod_pos fun _ zm =>
    crd_pos n (mem_sdiff.mp (sub (sz zm))).1)
  have next : A * (∏ p ∈ Z, (x p+1)) * (∏ p ∈ H ∪ (P \ Z), (x p+1)) =
      B * (∏ p ∈ Z, x p) * ∏ p ∈ H ∪ (P \ Z), x p := by
    rw [←diff, mul_assoc, mul_assoc B, mul_comm (∏ p ∈ Z, (x p+1)), mul_comm (∏ p ∈ Z, x p),
      prod_sdiff allsub, prod_sdiff allsub]
    exact eq
  rw [←plain] at cap
  exact kdn_count D large shape inc core (sdiff_subset.trans sub) pos next cap fit

/-- If at most j primes remain, a bound with j-k additional factors below
R already forces k+1 primes at least R. No prior count at R is needed. -/
theorem kdn_large (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (sub : X ⊆ kdnOutside n S b)
    (count : (kdnOutside n S b \ X).card ≤ j) (rp : 0 < R)
    (cap : (kdnU n S b / arnRatio X).den * R^(j-k) ≤ 2^h) (fit : kdnFits h k) :
    k < ((kdnOutside n S b \ X).filter fun q => R ≤ q).card := by
  let P := kdnOutside n S b \ X
  let W := P.filter fun q => R ≤ q
  let B := (kdnU n S b / arnRatio X).den
  have few : P.card ≤ j := count
  have core : {17,19,53,79} ⊆ cynH S b := by rw [shape]; cases b <;> decide
  obtain ⟨A, eq⟩ := kdn_cancel D large ha hb sub
  have low (Z : Finset ℕ) (sz : Z ⊆ P \ W) (le : Z.card ≤ j-k) :
      k < (P \ Z).card := by
    have bound : (∏ p ∈ Z, p) ≤ R^(j-k) := calc
      _ ≤ ∏ _p ∈ Z, R := by
        apply prod_le_prod'
        intro p pm
        obtain ⟨m, miss⟩ := mem_sdiff.mp (sz pm)
        exact le_of_not_ge fun big => miss (mem_filter.mpr ⟨m, big⟩)
      _ = R^Z.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right rp le
    exact kdn_move D large shape (cyn_sub S b) core (sdiff_subset.trans sdiff_subset)
      (Rat.den_pos _) eq (sz.trans sdiff_subset) ((Nat.mul_le_mul_left B bound).trans cap) fit
  by_cases enough : j-k ≤ (P \ W).card
  · obtain ⟨Z, sz, num⟩ := exists_subset_card_eq enough
    have hit := low Z sz num.le
    have size : (P \ Z).card + Z.card = P.card :=
      card_sdiff_add_card_eq_card (sz.trans sdiff_subset)
    omega
  have hit := low (P \ W) Subset.rfl (le_of_not_ge enough)
  have back : P \ (P \ W) = W := by
    ext p
    simp only [W, mem_sdiff, mem_filter]
    tauto
  rw [back] at hit
  exact hit

theorem kdn_floor (count : P.card ≤ j) (lo : ∀ p ∈ P, L ≤ p)
    (num : k < (P.filter fun q => R ≤ q).card) :
    k < j ∧ ((L:ℚ)/(L+1))^(j-(k+1)) * ((R:ℚ)/(R+1))^(k+1) ≤ arnRatio P := by
  obtain ⟨Z, sub, sz⟩ := exists_subset_card_eq (show k+1 ≤ _ from num)
  have inc : Z ⊆ P := sub.trans (filter_subset _ _)
  have total : (P \ Z).card + Z.card = P.card := card_sdiff_add_card_eq_card inc
  have high : ((R:ℚ)/(R+1))^(k+1) ≤ arnRatio Z :=
    ecp_coarse sz.le fun _ qm => (mem_filter.mp (sub qm)).2
  have mid : ((L:ℚ)/(L+1))^(j-(k+1)) ≤ arnRatio (P \ Z) :=
    ecp_coarse (show (P \ Z).card ≤ j-(k+1) by omega) fun q qm => lo q (mem_sdiff.mp qm).1
  refine ⟨by omega, ?_⟩
  apply le_trans (mul_le_mul mid high (by positivity) (prod_nonneg fun _ _ => by positivity))
  exact (prod_sdiff (f := fun q : ℕ => (q:ℚ)/(q+1)) inc).le

/-- A test on X alone. Charge X exactly and put all remaining ordinary
primes at the lower cutoff L, except for k+1 forced above the higher cutoff. -/
theorem kdn_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (sub : X ⊆ kdnOutside n S b)
    (lo : ∀ p ∈ kdnOutside n S b \ X, L ≤ p) :
    let spent := (∑ q ∈ X, branchCost q) + (if b then 6 else 0) + 5
    let j := kdnM n S - spent
    let U := kdnU n S b
    let r := arnRatio X
    spent ≤ kdnM n S ∧ U < r ∧
    ∀ R h k : ℕ, 0 < R → (U/r).den * R^(j-k) ≤ 2^h → kdnFits h k →
      k < j ∧ r * (((L:ℚ)/(L+1))^(j-(k+1)) * ((R:ℚ)/(R+1))^(k+1)) ≤ U * (1+1/2^500) := by
  intro spent j U r
  have budget := kdn_budget D hb sub
  have room : spent + (kdnOutside n S b \ X).card ≤ kdnM n S := by
    unfold spent
    rwa [Nat.add_assoc]
  have count : (kdnOutside n S b \ X).card ≤ j := by unfold j; omega
  obtain ⟨strict, upper⟩ := kdn_interval D large ha hb sub
  refine ⟨by omega, strict, ?_⟩
  intro R h k rp cap fit
  have many := kdn_large D large shape ha hb sub count rp cap fit
  obtain ⟨more, price⟩ := kdn_floor count lo many
  have nn : 0 ≤ r := prod_nonneg fun _ _ => by positivity
  exact ⟨more, (mul_le_mul_of_nonneg_left price nn).trans upper⟩

#print axioms kdn_move
#print axioms kdn_large
#print axioms kdn_floor
#print axioms kdn_complete

end FiveSeedForest
