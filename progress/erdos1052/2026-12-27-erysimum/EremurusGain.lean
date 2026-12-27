import EremurusCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n q r j k : ℕ} {S V W K : Finset ℕ} {f B : ℕ → ℕ} {b w : ℕ → ℚ} {L d z : ℚ}

/-- An absent preferred parent forces a larger multiplier on the actual edge. -/
theorem erm_step (h : 1 < q) (lo : 2 ≤ j) (le : j ≤ k) (eq : r+1 = q*k)
    (gain : (1+z) * ((q:ℚ)-ctiC false q) ≤ (q:ℚ)-2/(j:ℚ)) :
    1+z ≤ ctiY false r * ctiBoost false q := by
  have cast : (r:ℚ)+1 = q*(k:ℚ) := by exact_mod_cast eq
  have two : (2:ℚ) ≤ j := by exact_mod_cast lo
  have lift : (j:ℚ) ≤ k := by exact_mod_cast le
  have gamma : (2:ℚ) ≤ (2/(j:ℚ))*k :=
    (div_le_iff₀ (by linarith only [two, lift] : (0:ℚ) < k)).mp
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) lift)
  have gx := mul_le_mul_of_nonneg_right gain (by positivity : (0:ℚ) ≤ q*(k:ℚ))
  have gy := mul_le_mul_of_nonneg_right gamma (by positivity : (0:ℚ) ≤ q)
  have cost := mul_le_mul_of_nonneg_right (cti_unit false r).2 (by positivity : (0:ℚ) ≤ q)
  rw [ctiY, ctiBoost, div_mul_div_comm,
    le_div_iff₀ (mul_pos (by positivity) (cti_pos false h)), cast,
    show (r:ℚ) = q*(k:ℚ)-1 by linarith only [cast]]
  linarith only [gx, gy, cost]

theorem erm_adjust (D : Data n S) (C : chrClosed n S W)
    (edge : ∀ q ∈ V, b (f q) ≠ 0 → f q ∉ W → 2 ≤ B q ∧
      (1+b (f q)) * ((q:ℚ)-ctiC false q) ≤ (q:ℚ)-2/(B q:ℚ))
    (limit : ∀ q ∈ V, b (f q) ≠ 0 → f q ∉ W → q ∈ W →
      ∀ r ∈ W, ∀ k : ℕ, r+1 = q*k → (∀ x ∈ W, x ∣ r+1 → q ≤ x) → B q ≤ k)
    (q : ℕ) (qm : q ∈ W) :
    1+ermPay V W f b q ≤ ctiBoost false q ∧
      ∀ r ∈ W, q ∣ r+1 → (∀ x ∈ W, x ∣ r+1 → q ≤ x) →
        1+ermPay V W f b q ≤ ctiY false r * ctiBoost false q := by
  have h := (ced_spec D (C.1 qm)).1.one_lt
  by_cases off : ermPay V W f b q = 0
  · rw [off, add_zero]
    refine ⟨cti_boost false h, ?_⟩
    intro r rm dv least
    have one : ctiL false = 1 := by norm_num [ctiL, ctiNum]
    simpa only [ctiFactor, one, one_pow, one_mul] using cti_step false D C rm qm dv least
  have vm : q ∈ V := by
    by_contra miss
    exact off (by simp [ermPay, miss])
  have away : f q ∉ W := by
    intro hit
    exact off (by simp [ermPay, ermMiss, hit])
  have eq : ermPay V W f b q = b (f q) := by simp [ermPay, ermMiss, vm, away]
  rw [eq] at off ⊢
  obtain ⟨lo, gain⟩ := edge q vm off away
  constructor
  · rw [ctiBoost, le_div_iff₀ (cti_pos false h)]
    exact gain.trans (sub_le_self _ (by positivity))
  intro r rm dv least
  obtain ⟨k, link⟩ := dv
  exact erm_step h lo (limit q vm off away qm r rm k link least) link gain

/-- Each least child is used at most once. A vertex outside the image
retains its whole boost, which also pays the assigned gain. -/
theorem erm_forest (D : Data n S) (C : chrClosed n S W) (g : ℕ → ℚ) (nn : ∀ x, 0 ≤ g x)
    (steps : ∀ q ∈ W, 1+g q ≤ ctiBoost false q ∧
      ∀ r ∈ W, q ∣ r+1 → (∀ x ∈ W, x ∣ r+1 → q ≤ x) →
        1+g q ≤ ctiY false r * ctiBoost false q) :
    (1 + ∑ x ∈ W, g x) * (∏ x ∈ arn_terminals W, ctiY false x) ≤ arnRatio W := by
  let T := arn_terminals W
  let U := W \ T
  have leaves : T ⊆ W := filter_subset _ _
  have sub : U ⊆ W := sdiff_subset
  have pr (x : ℕ) (xm : x ∈ W) : 1 < x := (ced_spec D (C.1 xm)).1.one_lt
  obtain ⟨a, inj, spec⟩ := chr_injection D C.1
  let I := U.image a
  have cover : I ⊆ W := by
    intro q qm
    obtain ⟨r, rm, rfl⟩ := mem_image.mp qm
    exact (spec r rm).1
  have inside : (∏ q ∈ I, (1+g q)) ≤
      (∏ r ∈ U, ctiY false r) * (∏ q ∈ I, ctiBoost false q) := by
    unfold I
    rw [prod_image inj, prod_image inj, ←prod_mul_distrib]
    apply prod_le_prod (fun x _ => add_nonneg zero_le_one (nn (a x)))
    intro r rm
    obtain ⟨qm, dv, least⟩ := spec r rm
    exact (steps _ qm).2 r (sub rm) dv least
  have outside : (∏ q ∈ W \ I, (1+g q)) ≤ ∏ q ∈ W \ I, ctiBoost false q :=
    prod_le_prod (fun x _ => add_nonneg zero_le_one (nn x))
      (fun q qm => (steps q (mem_sdiff.mp qm).1).1)
  have pair : (∏ q ∈ W, (1+g q)) ≤
      (∏ r ∈ U, ctiY false r) * (∏ q ∈ W, ctiBoost false q) := by
    have hit := mul_le_mul outside inside
      (prod_nonneg fun q _ => add_nonneg zero_le_one (nn q))
      (prod_nonneg fun q qm => zero_le_one.trans (cti_boost false (pr q (mem_sdiff.mp qm).1)))
    rw [prod_sdiff cover, mul_left_comm _ (∏ r ∈ U, ctiY false r), prod_sdiff cover] at hit
    exact hit
  calc
    _ ≤ ((∏ r ∈ U, ctiY false r) * (∏ q ∈ W, ctiBoost false q)) *
        (∏ x ∈ T, ctiY false x) :=
      mul_le_mul_of_nonneg_right ((erm_add W g nn).trans pair)
        (prod_nonneg fun _ h => (cti_y_pos false (pr _ (leaves h))).le)
    _ = (∏ r ∈ W, ctiY false r) * (∏ q ∈ W, ctiBoost false q) := by
      rw [mul_right_comm, prod_sdiff leaves]
    _ = _ := by
      rw [←prod_mul_distrib]
      unfold arnRatio
      apply prod_congr rfl
      intro x xm
      have one : ctiL false = 1 := by norm_num [ctiL, ctiNum]
      simpa only [ctiFactor, one, one_pow, one_mul] using cti_cancel false (pr x xm)

theorem erm_keys (bp : ∀ x, 0 ≤ b x)
    (keys : ∀ x ∈ K \ W, 1 < x ∧ (1+b x) * ctiY false x ≤ 1) :
    (1 + ∑ x ∈ K \ W, b x) * (∏ x ∈ K \ W, ctiY false x) ≤ 1 := by
  apply le_trans (mul_le_mul_of_nonneg_right (erm_add (K \ W) b bp)
    (prod_nonneg fun x xm => (cti_y_pos false (keys x xm).1).le))
  rw [←prod_mul_distrib]
  exact prod_le_one (fun x xm => mul_nonneg (add_nonneg zero_le_one (bp x))
    (cti_y_pos false (keys x xm).1).le) (fun x xm => (keys x xm).2)

/-- A single cardinality test for all missing keys and parents.
An absent child passes its assigned weight to the next edge. -/
theorem erm_gain (D : Data n S) (C : chrClosed n S W) (dp : 0 ≤ d)
    (bp : ∀ x, 0 ≤ b x)
    (cover : ∀ x ∈ V, x ∈ W ∨ x ∈ K ∨ x ∈ V.image f)
    (cap : ∀ x ∈ V, w x ≤ L ∧ w x + b (f x) ≤ b x)
    (keys : ∀ x ∈ K \ W, 1 < x ∧ (1+b x) * ctiY false x ≤ 1)
    (edge : ∀ q ∈ V, b (f q) ≠ 0 → f q ∉ W → 2 ≤ B q ∧
      (1+b (f q)) * ((q:ℚ)-ctiC false q) ≤ (q:ℚ)-2/(B q:ℚ))
    (limit : ∀ q ∈ V, b (f q) ≠ 0 → f q ∉ W → q ∈ W →
      ∀ r ∈ W, ∀ k : ℕ, r+1 = q*k → (∀ x ∈ W, x ∣ r+1 → q ≤ x) → B q ≤ k)
    (H : d * arnRatio W ≤ (∏ x ∈ arn_terminals W, ctiY false x) *
      (∏ x ∈ K \ W, ctiY false x)) :
    d * (1 + (∑ x ∈ V, w x) - ((V ∩ W).card:ℚ)*L) ≤ 1 := by
  let A := ∑ x ∈ W, ermPay V W f b x
  let Z := ∑ x ∈ K \ W, b x
  have nn := erm_nn V W f bp
  have ap : 0 ≤ A := sum_nonneg fun x _ => nn x
  have zp : 0 ≤ Z := sum_nonneg fun x _ => bp x
  have lower : 1 + (∑ x ∈ V, w x) - ((V ∩ W).card:ℚ)*L ≤ (1+A)*(1+Z) := by
    have used : (∑ x ∈ V, w x) ≤ ((V ∩ W).card:ℚ)*L + (Z + A) :=
      erm_count bp cover cap
    linarith only [used, mul_nonneg ap zp]
  have forest := erm_forest D C _ nn (erm_adjust D C edge limit)
  have free := erm_keys bp keys
  have pos : 0 < arnRatio W := by
    unfold arnRatio
    apply prod_pos
    intro q qm
    have h := (ced_spec D (C.1 qm)).1.pos
    positivity
  have nz : 0 ≤ (1+Z)*(∏ x ∈ K \ W, ctiY false x) :=
    mul_nonneg (add_nonneg zero_le_one zp)
      (prod_nonneg fun x xm => (cti_y_pos false (keys x xm).1).le)
  apply (mul_le_mul_of_nonneg_left lower dp).trans
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = ((1+A)*(1+Z))*(d*arnRatio W) := by ring
    _ ≤ ((1+A)*(1+Z))*((∏ x ∈ arn_terminals W, ctiY false x) *
        (∏ x ∈ K \ W, ctiY false x)) := mul_le_mul_of_nonneg_left H
      (mul_nonneg (add_nonneg zero_le_one ap) (add_nonneg zero_le_one zp))
    _ = ((1+A)*(∏ x ∈ arn_terminals W, ctiY false x)) *
        ((1+Z)*(∏ x ∈ K \ W, ctiY false x)) := mul_mul_mul_comm _ _ _ _
    _ ≤ arnRatio W * 1 := mul_le_mul forest free nz pos.le
    _ = 1 * arnRatio W := mul_comm _ _

#print axioms erm_step
#print axioms erm_adjust
#print axioms erm_forest
#print axioms erm_keys
#print axioms erm_gain

end FiveSeedForest
