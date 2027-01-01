import Bellflower53Bound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Substitute x for the dyadic power and y for its kth power. -/
def bflEval (x y r : ℕ) : ℕ :=
  (y^r+1)*(x+1) + (y+1)*(x^r+1)

/-- Only the two varying powers require modular exponentiation in a row. -/
noncomputable def bflCheck (x y m r : ℕ) : Bool :=
  decide (((axpPow y m 15 r+1)*(x+1) + (y+1)*(axpPow x m 15 r+1)) % m = 0)

/-- The old representative a lifts to a+d*j, with d the old period.
The digit range enforces both the new period and the cap c. -/
noncomputable def bflRows (x y p c : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [0] fun i old =>
    let d := axpPeriod p i
    let candidates := old.flatMap fun a =>
      (List.range (min (axpStep p i) ((c-a)/d+1))).map fun j => a+d*j
    candidates.filter (bflCheck x y (p^(i+1)))

variable {x y u v r l m k d a c step p : ℕ}

theorem bfl_eval (hx : x ≡ u [MOD m]) (hy : y ≡ v [MOD m]) (l : ℕ) :
    bflEval x y l ≡ bflEval u v l [MOD m] :=
  (((hy.pow l).add_right 1).mul (hx.add_right 1)).add
    ((hy.add_right 1).mul ((hx.pow l).add_right 1))

#print axioms bfl_eval

/-- A period of x works for every power of x, including reduced powers. -/
theorem bfl_period (per : x^d ≡ 1 [MOD m]) (rep : y ≡ x^k [MOD m]) :
    y^d ≡ 1 [MOD m] := by
  have both := rep.pow d
  rw [←pow_mul x k d,Nat.mul_comm k d,pow_mul x d k] at both
  have right := per.pow k
  rw [one_pow] at right
  exact both.trans right

#print axioms bfl_period

/-- Simultaneously reducing the two variable exponents preserves a hit. -/
theorem bfl_check (small : r < 2^15) (hx : x^r ≡ x^l [MOD m])
    (hy : y^r ≡ y^l [MOD m]) (hit : bflEval x y l ≡ 0 [MOD m]) :
    bflCheck x y m r = true := by
  have left : axpPow y m 15 r ≡ y^l [MOD m] := by
    rw [axp_pow y m 15 r small]
    exact (Nat.mod_modEq _ _).trans hy
  have right : axpPow x m 15 r ≡ x^l [MOD m] := by
    rw [axp_pow x m 15 r small]
    exact (Nat.mod_modEq _ _).trans hx
  have zero := (((left.add_right 1).mul_right (x+1)).add
    ((right.add_right 1).mul_left (y+1))).trans hit
  unfold bflCheck
  exact decide_eq_true (Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp zero))

#print axioms bfl_check

/-- If the new residue r lies below the new period and under the cap,
the list generated from its old residue a includes the required digit. -/
theorem bfl_digit (pos : 0 < d) (small : r < d*step)
    (repr : a+d*(r/d) = r) (fit : r ≤ c) :
    r/d < min step ((c-a)/d+1) := by
  apply lt_min_iff.mpr
  constructor
  · apply (Nat.div_lt_iff_lt_mul pos).mpr
    rwa [Nat.mul_comm step d]
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.mul_comm (r/d) d]
  omega

#print axioms bfl_digit

/-- Every true hit modulo p^7 would survive at every level through p^5. -/
theorem bfl_survives (cap : l ≤ c) (small : c < 2^15)
    (periods : ∀ i ≤ 5, 0 < axpPeriod p i ∧
      x^(axpPeriod p i) ≡ 1 [MOD p^i] ∧ y^(axpPeriod p i) ≡ 1 [MOD p^i])
    (hit : bflEval x y l ≡ 0 [MOD p^7]) :
    ∀ i ≤ 5, l % axpPeriod p i ∈ bflRows x y p c i := by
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
    have check : bflCheck x y (p^(i+1)) r = true :=
      bfl_check (fit.trans_lt small) (axp_reduce (k := l) hx) (axp_reduce (k := l) hy) level
    change r ∈
      ((bflRows x y p c i).flatMap fun a =>
        (List.range (min (axpStep p i) ((c-a)/d+1))).map fun j => a+d*j).filter
          (bflCheck x y (p^(i+1)))
    refine List.mem_filter.mpr ⟨?_,check⟩
    refine List.mem_flatMap.mpr ⟨l%d,ih (by omega),?_⟩
    exact List.mem_map.mpr ⟨r/d,List.mem_range.mpr digit,repr⟩

#print axioms bfl_survives

end FiveSeedForest
