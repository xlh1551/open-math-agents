import Yew53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n A B k h C : ℕ} {S H P : Finset ℕ}

/-- Without fixing the four-base lower bound, the same argument bounds the
full shifted product of the retained repeated bases. -/
theorem znn_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (inc : H ⊆ S)
    (sub : P ⊆ crdOutside n S \ S) (bp : 0 < B) (count : P.card ≤ k)
    (eq : A * (∏ p ∈ H ∪ P, (crdPower n p+1)) = B * ∏ p ∈ H ∪ P, crdPower n p) :
    (∏ p ∈ H, (crdPower n p+1)) ≤ ((5+k)*B)^(2^k) := by
  let x := crdPower n
  have out (p : ℕ) (pm : p ∈ P) := (mem_sdiff.mp (sub pm)).2
  have dis : Disjoint H P := disjoint_left.mpr fun p hm pm => out p pm (inc hm)
  have allsub : H ∪ P ⊆ crdOutside n S := union_subset
    (fun _ pm => crd_cover D (inc pm)) (sub.trans sdiff_subset)
  have pos (p : ℕ) (pm : p ∈ H ∪ P) : 0 < x p := crd_pos n (allsub pm)
  have safe (q : ℕ) (_ : q ∈ H ∪ P) (sm : q ∈ S) (p : ℕ) (pm : p ∈ H ∪ P)
      (le : x q ≤ x p) := euc_safe D large shape sm (allsub pm) le
  have size : (H ∪ P).card ≤ 5+k := (card_union_le _ _).trans (Nat.add_le_add
    ((card_le_card inc).trans (show S.card ≤ 5 by rw [shape]; decide)) count)
  have bound := dgt_bound (H ∪ P) x pos bp size safe eq
  have diff : (H ∪ P) \ S = P := by
    ext p
    constructor
    · intro m
      obtain ⟨pm, miss⟩ := mem_sdiff.mp m
      exact (mem_union.mp pm).resolve_left fun h => miss (inc h)
    intro m
    exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inr m), out p m⟩
  rw [diff] at bound
  have co : Nat.Coprime (∏ p ∈ H, (x p+1)) (∏ p ∈ H, x p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p pm
    apply Nat.coprime_prod_right_iff.mpr
    intro q qm
    exact (((D.repeated q).mp (inc qm)).1.coprime_iff_not_dvd.mpr
      (euc_avoid D large shape (inc pm) (inc qm))).symm.pow_right _
  have hit : (∏ p ∈ H, (x p+1)) ∣ B * ∏ p ∈ P, x p := by
    apply co.dvd_of_dvd_mul_right
    rw [mul_assoc, mul_comm (∏ p ∈ P, x p), ←prod_union dis, ←eq, prod_union dis]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have pp : 0 < ∏ p ∈ P, x p := prod_pos fun _ m => pos _ (mem_union.mpr (Or.inr m))
  calc
    (∏ p ∈ H, (x p+1)) ≤ B * ∏ p ∈ P, x p := Nat.le_of_dvd (Nat.mul_pos bp pp) hit
    _ ≤ (5+k)*B * ((5+k)*B)^(2^P.card-1) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by omega)) bound
    _ = ((5+k)*B)^(2^P.card) := by rw [←pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos P.card)]
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right Nat.zero_lt_two count)

/-- The height C can be chosen independently of h and k. Only a small
integer comparison is required, even when the lower bound has billions
of binary digits. -/
theorem znn_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (inc : H ⊆ S) (sub : P ⊆ crdOutside n S \ S)
    (bp : 0 < B)
    (eq : A * (∏ p ∈ H ∪ P, (crdPower n p+1)) = B * ∏ p ∈ H ∪ P, crdPower n p)
    (high : 2^C < ∏ p ∈ H, (crdPower n p+1))
    (cap : B ≤ 2^h) (small : k ≤ 27) (fit : (h+5)*2^k ≤ C) : k < P.card := by
  by_contra! few
  have low : (5+k)*B ≤ 2^(h+5) := by
    rw [pow_add, mul_comm (5+k)]
    exact Nat.mul_le_mul cap (show 5+k ≤ 2^5 by omega)
  apply high.not_ge
  calc
    _ ≤ ((5+k)*B)^(2^k) := znn_bound D large shape inc sub bp few eq
    _ ≤ (2^(h+5))^(2^k) := Nat.pow_le_pow_left low _
    _ = 2^((h+5)*2^k) := (pow_mul _ _ _).symm
    _ ≤ 2^C := Nat.pow_le_pow_right Nat.zero_lt_two fit

#print axioms znn_bound
#print axioms znn_count

end FiveSeedForest
