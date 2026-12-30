import Acer53Balance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

variable {n p x y : ℕ} {S H : Finset ℕ}

theorem acr_residue (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pm : p ∈ S ∪ (crdOutside n S \ S).filter (yrrRoot n S)) :
    Nat.ModEq 48 (crdPower n p) 1 := by
  rcases mem_union.mp pm with sm|rm
  · have shape := (scl_equality D large cost).1
    have facts : ∀ s ∈ crlLabels 53, 4 ∣ 2^yrrLevel s ∧ Nat.ModEq 48 (s^4) 1 := by
      decide +kernel
    obtain ⟨low, res⟩ := facts p (shape ▸ sm)
    have level := yrr_level D large shape (((trx_complete D large cost).2 at60).1) sm
    obtain ⟨k, eq⟩ := low.trans level
    rw [crdPower, eq, pow_mul]
    simpa only [one_pow] using res.pow k
  obtain ⟨qm, root⟩ := mem_filter.mp rm
  have stride := (yrr_root D large (scl_equality D large cost).1
    (((trx_complete D large cost).2 at60).1) qm root).1
  obtain ⟨m, out⟩ := mem_sdiff.mp qm
  obtain ⟨eq, pr, _⟩ := crl_plain D m out
  rw [eq]
  change p % 48 = 1 % 48
  have pos := pr.one_lt
  omega

theorem acr_product {f : ℕ → ℕ} (same : ∀ p ∈ H, Nat.ModEq 24 (f p) 1) :
    Nat.ModEq 24 (∏ p ∈ H, f p) 1 := by
  induction H using Finset.induction_on with
  | empty => rw [prod_empty]
  | @insert p H miss ih =>
    rw [prod_insert miss]
    simpa only [one_mul] using
      (same p (mem_insert_self _ _)).mul (ih fun q qm => same q (mem_insert_of_mem qm))

theorem acr_half (same : ∀ p ∈ H, Nat.ModEq 48 (crdPower n p) 1) :
    ∃ g, (∏ p ∈ H, (crdPower n p+1)) = 2^H.card*g ∧ Nat.ModEq 24 g 1 := by
  let f := fun p => (crdPower n p+1)/2
  have each (p : ℕ) (pm : p ∈ H) : crdPower n p+1 = 2*f p ∧ Nat.ModEq 24 (f p) 1 := by
    have h := same p pm
    unfold Nat.ModEq at h
    unfold f Nat.ModEq
    omega
  refine ⟨∏ p ∈ H, f p, ?_, acr_product (fun p pm => (each p pm).2)⟩
  rw [prod_congr (s₂ := H) rfl (fun p pm => (each p pm).1), prod_mul_distrib, prod_const]

/-- When the remaining powers all equal one modulo 48, the halved
shifts agree with them modulo 24. -/
theorem acr_small (size : H.card = 27) (dyadic : 2^32 ∣ y)
    (same : ∀ p ∈ H, Nat.ModEq 48 (crdPower n p) 1)
    (bal : acrM*y * (∏ p ∈ H, (crdPower n p+1)) = 2^60*x * ∏ p ∈ H, crdPower n p) :
    Nat.ModEq 24 (acrM*(y/2^32)) (2*x) := by
  obtain ⟨g, eq, gm⟩ := acr_half same
  have P := acr_product (f := crdPower n) (fun p pm =>
    (same p pm).of_dvd (by decide : 24 ∣ 48))
  rw [size] at eq
  rw [eq] at bal
  have cut : acrM*(y/2^32)*g = 2*x*∏ p ∈ H, crdPower n p := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2^59)
    calc
      _ = acrM*(2^32*(y/2^32))*(2^27*g) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' dyadic, bal]; ring
  have left := gm.mul_left (acrM*(y/2^32))
  have right := P.mul_left (2*x)
  rw [cut, mul_one] at left
  rw [mul_one] at right
  exact left.symm.trans right

/-- A single additional ordinary vertex still leaves all powers equal
to one modulo three. -/
theorem acr_big (D : Data n S) (sub : H ⊆ crdOutside n S) (size : H.card = 28)
    (bal : acrM*y * (∏ p ∈ H, (crdPower n p+1)) = 2^60*x * ∏ p ∈ H, crdPower n p) :
    Nat.ModEq 3 (acrM*y*2^28) (2^60*x) := by
  have left := (tgn_prod (Z := H) (f := fun p => crdPower n p+1) (c := 2)
    (fun p pm => (tgn_residue D p (sub pm)).add_right 1)).mul_left (acrM*y)
  have right := (tgn_prod (Z := H) (f := crdPower n) (c := 1)
    (fun p pm => tgn_residue D p (sub pm))).mul_left (2^60*x)
  rw [bal, size] at left
  rw [one_pow, mul_one] at right
  exact left.symm.trans right

#print axioms acr_residue
#print axioms acr_product
#print axioms acr_half
#print axioms acr_small
#print axioms acr_big

end FiveSeedForest
