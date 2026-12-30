import Acer53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

variable {n p x y : ℕ} {S H : Finset ℕ}

theorem ado_residue (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pm : p ∈ S ∪ (crdOutside n S \ S).filter (yrrRoot n S)) :
    Nat.ModEq 3072 (crdPower n p) 1 := by
  have shape := (scl_equality D large cost).1
  have four := ((trx_complete D large cost).2 at60).1
  rcases mem_union.mp pm with sm | rm
  · let stride := fun s : ℕ => 2^(if s = 17 then 9 else 12)
    have facts : ∀ s ∈ crlLabels 53,
        stride s ∣ 2^yrrLevel s ∧ Nat.ModEq 3072 (s^stride s) 1 := by
      decide +kernel
    obtain ⟨low, res⟩ := facts p (shape ▸ sm)
    obtain ⟨k, eq⟩ := low.trans (yrr_level D large shape four sm)
    rw [crdPower, eq, pow_mul]
    simpa only [one_pow] using res.pow k
  obtain ⟨qm, root⟩ := mem_filter.mp rm
  have stride := (yrr_root D large shape four qm root).1
  obtain ⟨m, out⟩ := mem_sdiff.mp qm
  obtain ⟨eq, pr, _⟩ := crl_plain D m out
  rw [eq]
  change p % 3072 = 1 % 3072
  have pos := pr.one_lt
  omega

theorem ado_product {f : ℕ → ℕ} (same : ∀ p ∈ H, Nat.ModEq 1536 (f p) 1) :
    Nat.ModEq 1536 (∏ p ∈ H, f p) 1 := by
  induction H using Finset.induction_on with
  | empty => rw [prod_empty]
  | @insert p H miss ih =>
    rw [prod_insert miss]
    simpa only [one_mul] using
      (same p (mem_insert_self _ _)).mul (ih fun q qm => same q (mem_insert_of_mem qm))

theorem ado_half (same : ∀ p ∈ H, Nat.ModEq 3072 (crdPower n p) 1) :
    ∃ g, (∏ p ∈ H, (crdPower n p+1)) = 2^H.card*g ∧ Nat.ModEq 1536 g 1 := by
  let f := fun p => (crdPower n p+1)/2
  have each (p : ℕ) (pm : p ∈ H) : crdPower n p+1 = 2*f p ∧ Nat.ModEq 1536 (f p) 1 := by
    have h := same p pm
    unfold Nat.ModEq at h
    unfold f Nat.ModEq
    omega
  refine ⟨∏ p ∈ H, f p, ?_, ado_product (fun p pm => (each p pm).2)⟩
  rw [prod_congr (s₂ := H) rfl (fun p pm => (each p pm).1), prod_mul_distrib, prod_const]

theorem ado_small {j : ℕ} (size : H.card = 26) (dyadic : 2^(55-j) ∣ y)
    (lower : 21 ≤ j) (upper : j ≤ 55)
    (same : ∀ p ∈ H, Nat.ModEq 3072 (crdPower n p) 1)
    (bal : acrM*y * (∏ p ∈ H, (crdPower n p+1)) = 2^60*x * ∏ p ∈ H, crdPower n p) :
    Nat.ModEq 1536 (acrM*(y/2^(55-j))) (2^(j-21)*x) := by
  obtain ⟨g, eq, gm⟩ := ado_half same
  have P := ado_product (f := crdPower n) (fun p pm =>
    (same p pm).of_dvd (by decide : 1536 ∣ 3072))
  rw [size] at eq
  rw [eq] at bal
  have exponents : 55-j + 26 + (j-21) = 60 := by omega
  have splitPower : (2 : ℕ)^(55-j) * 2^26 * 2^(j-21) = 2^60 := by
    rw [← pow_add, ← pow_add, exponents]
  have cut : acrM*(y/2^(55-j))*g = 2^(j-21)*x*∏ p ∈ H, crdPower n p := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ)^(55-j)*2^26 by positivity)
    calc
      _ = acrM*(2^(55-j)*(y/2^(55-j)))*(2^26*g) := by ring
      _ = 2^60*x * ∏ p ∈ H, crdPower n p := by rw [Nat.mul_div_cancel' dyadic, bal]
      _ = _ := by rw [← splitPower]; ring
  have left := gm.mul_left (acrM*(y/2^(55-j)))
  have right := P.mul_left (2^(j-21)*x)
  rw [cut, mul_one] at left
  rw [mul_one] at right
  exact left.symm.trans right

theorem ado_big (D : Data n S) (sub : H ⊆ crdOutside n S)
    (bal : acrM*y * (∏ p ∈ H, (crdPower n p+1)) = 2^60*x * ∏ p ∈ H, crdPower n p) :
    Nat.ModEq 3 (acrM*y*2^H.card) (2^60*x) := by
  have left := (tgn_prod (Z := H) (f := fun p => crdPower n p+1) (c := 2)
    (fun p pm => (tgn_residue D p (sub pm)).add_right 1)).mul_left (acrM*y)
  have right := (tgn_prod (Z := H) (f := crdPower n) (c := 1)
    (fun p pm => tgn_residue D p (sub pm))).mul_left (2^60*x)
  rw [bal] at left
  rw [one_pow, mul_one] at right
  exact left.symm.trans right

theorem ado_one {b : ℕ} (size : H.card = 26) (dyadic : 2^33 ∣ y) (eq : p+1 = 2*b)
    (same : ∀ s ∈ H, Nat.ModEq 3072 (crdPower n s) 1)
    (bal : acrM*y * ((p+1) * ∏ s ∈ H, (crdPower n s+1)) =
      2^60*x * (p * ∏ s ∈ H, crdPower n s)) :
    Nat.ModEq 1536 (acrM*(y/2^33)*b) (x*p) := by
  obtain ⟨g, halves, gm⟩ := ado_half same
  have P := ado_product (f := crdPower n) (fun s sm =>
    (same s sm).of_dvd (by decide : 1536 ∣ 3072))
  rw [size] at halves
  rw [eq, halves] at bal
  have cut : acrM*(y/2^33)*b*g = x*p*∏ s ∈ H, crdPower n s := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2^60)
    calc
      _ = acrM*(2^33*(y/2^33))*((2*b)*(2^26*g)) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' dyadic, bal]; ring
  have left := gm.mul_left (acrM*(y/2^33)*b)
  have right := P.mul_left (x*p)
  rw [cut, mul_one] at left
  rw [mul_one] at right
  exact left.symm.trans right

#print axioms ado_residue
#print axioms ado_product
#print axioms ado_half
#print axioms ado_small
#print axioms ado_big
#print axioms ado_one

end FiveSeedForest
