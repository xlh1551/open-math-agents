import Bluestar53Bound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Only the two varying powers require modular exponentiation in a row. -/
noncomputable def bstCheck (x y m r : ℕ) : Bool :=
  decide (((axpPow y m 17 r+1)*(x+1) + (y+1)*(axpPow x m 17 r+1)) % m = 0)

/-- The old representative a lifts to a+d*j, with d the old period.
The digit range enforces both the new period and the cap c. -/
noncomputable def bstRows (x y p c : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [0] fun i old =>
    let d := axpPeriod p i
    let candidates := old.flatMap fun a =>
      (List.range (min (axpStep p i) ((c-a)/d+1))).map fun j => a+d*j
    candidates.filter (bstCheck x y (p^(i+1)))

variable {x y r l m c p : ℕ}

/-- Simultaneously reducing the two variable exponents preserves a hit. -/
theorem bst_check (small : r < 2^17) (hx : x^r ≡ x^l [MOD m])
    (hy : y^r ≡ y^l [MOD m]) (hit : bflEval x y l ≡ 0 [MOD m]) :
    bstCheck x y m r = true := by
  have left : axpPow y m 17 r ≡ y^l [MOD m] := by
    rw [axp_pow y m 17 r small]
    exact (Nat.mod_modEq _ _).trans hy
  have right : axpPow x m 17 r ≡ x^l [MOD m] := by
    rw [axp_pow x m 17 r small]
    exact (Nat.mod_modEq _ _).trans hx
  have zero := (((left.add_right 1).mul_right (x+1)).add
    ((right.add_right 1).mul_left (y+1))).trans hit
  unfold bstCheck
  exact decide_eq_true (Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp zero))

#print axioms bst_check

/-- Every true hit modulo p^7 would survive at every level through p^5. -/
theorem bst_survives (cap : l ≤ c) (small : c < 2^17)
    (periods : ∀ i ≤ 5, 0 < axpPeriod p i ∧
      x^(axpPeriod p i) ≡ 1 [MOD p^i] ∧ y^(axpPeriod p i) ≡ 1 [MOD p^i])
    (hit : bflEval x y l ≡ 0 [MOD p^7]) :
    ∀ i ≤ 5, l % axpPeriod p i ∈ bstRows x y p c i := by
  intro i
  induction i with
  | zero =>
    intro _
    change l % 1 ∈ ([0] : List ℕ)
    exact List.mem_singleton.mpr (Nat.mod_one l)
  | succ i ih =>
    intro upper
    let d := axpPeriod p i
    let next := axpPeriod p (i+1)
    let r := l % next
    have dv : d ∣ next := ⟨axpStep p i,rfl⟩
    have pos : 0 < d := (periods i (by omega)).1
    obtain ⟨nextPos,hx,hy⟩ := periods (i+1) upper
    have below : r < d*axpStep p i := Nat.mod_lt _ nextPos
    have fit : r ≤ c := (Nat.mod_le _ _).trans cap
    have repr : l%d+d*(r/d) = r := by
      have old : r%d = l%d := Nat.mod_mod_of_dvd _ dv
      rw [←old,Nat.mod_add_div]
    have digit := bfl_digit pos below repr fit
    have level := hit.of_dvd (pow_dvd_pow p (by omega : i+1 ≤ 7))
    have check : bstCheck x y (p^(i+1)) r = true :=
      bst_check (fit.trans_lt small) (axp_reduce (k := l) hx) (axp_reduce (k := l) hy) level
    change r ∈
      ((bstRows x y p c i).flatMap fun a =>
        (List.range (min (axpStep p i) ((c-a)/d+1))).map fun j => a+d*j).filter
          (bstCheck x y (p^(i+1)))
    refine List.mem_filter.mpr ⟨?_,check⟩
    refine List.mem_flatMap.mpr ⟨l%d,ih (by omega),?_⟩
    exact List.mem_map.mpr ⟨r/d,List.mem_range.mpr digit,repr⟩

#print axioms bst_survives

end FiveSeedForest
