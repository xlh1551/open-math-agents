import Zinnia53Bound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n A B j k h C R : ℕ} {S H P X Z : Finset ℕ} {b : Bool}

/-- Move Z from the remaining ordinary primes into the integer coefficients.
The new right coefficient is exactly B times the product of Z. -/
theorem znn_move (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (inc : H ⊆ S)
    (sub : P ⊆ crdOutside n S \ S) (bp : 0 < B)
    (eq : A * (∏ p ∈ H ∪ P, (crdPower n p+1)) = B * ∏ p ∈ H ∪ P, crdPower n p)
    (high : 2^C < ∏ p ∈ H, (crdPower n p+1))
    (sz : Z ⊆ P) (cap : B * (∏ p ∈ Z, p) ≤ 2^h)
    (small : k ≤ 27) (fit : (h+5)*2^k ≤ C) :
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
  exact znn_count D large shape inc (sdiff_subset.trans sub) pos next high cap small fit

/-- If at most j primes remain, a bound with j-k additional factors below
R already forces k+1 primes at least R. No prior count at R is needed. -/
theorem znn_large (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (sub : X ⊆ kdnOutside n S b)
    (high : 2^C < ∏ p ∈ cynH S b, (crdPower n p+1))
    (count : (kdnOutside n S b \ X).card ≤ j) (rp : 0 < R)
    (cap : (kdnU n S b / arnRatio X).den * R^(j-k) ≤ 2^h)
    (small : k ≤ 27) (fit : (h+5)*2^k ≤ C) :
    k < ((kdnOutside n S b \ X).filter fun q => R ≤ q).card := by
  let P := kdnOutside n S b \ X
  let W := P.filter fun q => R ≤ q
  let B := (kdnU n S b / arnRatio X).den
  have few : P.card ≤ j := count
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
    exact znn_move D large shape (cyn_sub S b) (sdiff_subset.trans sdiff_subset)
      (Rat.den_pos _) eq high (sz.trans sdiff_subset) ((Nat.mul_le_mul_left B bound).trans cap) small fit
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

#print axioms znn_move
#print axioms znn_large

end FiveSeedForest
