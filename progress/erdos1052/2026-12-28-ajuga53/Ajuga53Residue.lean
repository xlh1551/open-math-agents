import Agave53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

variable {n L j h k x y : ℕ} {S Y H : Finset ℕ} {J : List ℕ}

theorem aju_small (size : H.card = 5+h) (lower : h ≤ j) (upper : j ≤ 55)
    (dyadic : 2^(55-j) ∣ y) (same : ∀ p ∈ H, Nat.ModEq 3072 (crdPower n p) 1)
    (bal : acrM*y * (∏ p ∈ H, (crdPower n p+1)) = 2^60*x * ∏ p ∈ H, crdPower n p) :
    Nat.ModEq 1536 (acrM*(y/2^(55-j))) (2^(j-h)*x) := by
  obtain ⟨g, eq, gm⟩ := ado_half same
  have P := ado_product (f := crdPower n) (fun p pm =>
    (same p pm).of_dvd (by decide : 1536 ∣ 3072))
  rw [size] at eq
  rw [eq] at bal
  have exponents : 55-j + (5+h) + (j-h) = 60 := by omega
  have splitPower : (2 : ℕ)^(55-j) * 2^(5+h) * 2^(j-h) = 2^60 := by
    rw [← pow_add, ← pow_add, exponents]
  have cut : acrM*(y/2^(55-j))*g = 2^(j-h)*x*∏ p ∈ H, crdPower n p := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ)^(55-j)*2^(5+h) by positivity)
    calc
      _ = acrM*(2^(55-j)*(y/2^(55-j)))*(2^(5+h)*g) := by ring
      _ = 2^60*x * ∏ p ∈ H, crdPower n p := by rw [Nat.mul_div_cancel' dyadic, bal]
      _ = _ := by rw [← splitPower]; ring
  have left := gm.mul_left (acrM*(y/2^(55-j)))
  have right := P.mul_left (2^(j-h)*x)
  rw [cut, mul_one] at left
  rw [mul_one] at right
  exact left.symm.trans right

theorem aju_residue (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : ord53State n S Y L j h k x y J) :
    k ≤ h ∧ Nat.ModEq 3 (acrM*y*2^(5+h)) (2^60*x) ∧
      (h = k → 2^(55-j) ∣ y → Nat.ModEq 1536 (acrM*(y/2^(55-j))) (2^(j-h)*x)) := by
  obtain ⟨count, roots, r, price, tail⟩ := state
  let O := kdnOutside n S false \ Y
  let H := crdOutside n S \ Y
  change O.card = h at count
  have four := ((trx_complete D large cost).2 at60).1
  have hb : false = true ↔ ¬4 ∣ n.factorization 11 := by simp [four]
  have paid := kdn_budget D hb tail.1
  have spent := tail.2.2.2.1
  change (∑ q ∈ Y, branchCost q) + (5 + O.card) ≤ kdnM n S at paid
  change (∑ q ∈ Y, branchCost q) + 5 + j = 60 at spent
  have lower : h ≤ j := by omega
  have upper : j ≤ 55 := by omega
  have rootSub : adoRoots n S \ Y ⊆ O := by
    intro p pm
    obtain ⟨rm, fresh⟩ := mem_sdiff.mp pm
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (ado_root_mem D large cost at60 rm).1).1, fresh⟩
  have rootCount := card_le_card rootSub
  have plain : Y ⊆ crdOutside n S \ S := by simpa only [ado_outside] using tail.1
  have split : H = S ∪ O := by
    ext p
    simp only [H, O, ado_outside, mem_sdiff, mem_union]
    have outside : p ∈ S → p ∈ crdOutside n S := fun sm => crd_cover D sm
    have fresh : p ∈ S → p ∉ Y := fun sm ym => (mem_sdiff.mp (plain ym)).2 sm
    tauto
  have dis : Disjoint S O := by
    apply disjoint_left.mpr
    intro p sm pm
    have ordinary := (mem_sdiff.mp pm).1
    rw [ado_outside] at ordinary
    exact (mem_sdiff.mp ordinary).2 sm
  have five : S.card = 5 := by rw [(scl_equality D large cost).1]; decide
  have size : H.card = 5+h := by rw [split, card_union_of_disjoint dis, five, count]
  have bal : acrM*y * (∏ p ∈ H, (crdPower n p+1)) = 2^60*x * ∏ p ∈ H, crdPower n p :=
    acr_balance D large cost at60 plain (tail.2.1 ▸ price)
  have modThree := ado_big D (H := H) sdiff_subset bal
  rw [size] at modThree
  refine ⟨by omega, modThree, ?_⟩
  intro full dyadic
  have allRoots : adoRoots n S \ Y = O := eq_of_subset_of_card_le rootSub (by omega)
  apply aju_small size lower upper dyadic _ bal
  intro p pm
  rw [split] at pm
  apply ado_residue D large cost at60
  rcases mem_union.mp pm with sm | om
  · exact mem_union.mpr (Or.inl sm)
  rw [← allRoots] at om
  exact mem_union.mpr (Or.inr (mem_sdiff.mp om).1)

#print axioms aju_small
#print axioms aju_residue

end FiveSeedForest
