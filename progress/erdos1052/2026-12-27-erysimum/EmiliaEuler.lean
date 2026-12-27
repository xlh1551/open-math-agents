import ElderberryComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {P F X : Finset ℕ} {p r t : ℕ} {a b u v : ℚ}

def emiGood (P F : Finset ℕ) : Prop :=
  ∀ y ∈ F, 0 < y ∧ y.primeFactors ⊆ P ∧ ∀ z : ℕ, z ∣ y → z ∈ F

def emiSum (F : Finset ℕ) (r : ℕ) : ℚ :=
  ∑ y ∈ F.filter (fun y => y % 3 = r), (1:ℚ)/y

def emiCap (P : Finset ℕ) (a b : ℚ) : Prop :=
  ∀ F : Finset ℕ, emiGood P F → emiSum F 1 ≤ a ∧ emiSum F 2 ≤ b

def emiStrip (F : Finset ℕ) (p : ℕ) : Finset ℕ :=
  F.filter fun y => ¬p ∣ y

theorem emi_strip (ok : emiGood (insert p P) F) : emiGood P (emiStrip F p) := by
  intro y ym
  obtain ⟨yf, no⟩ := mem_filter.mp ym
  obtain ⟨pos, supp, down⟩ := ok y yf
  refine ⟨pos, ?_, ?_⟩
  · intro q qm
    rcases mem_insert.mp (supp qm) with eq|h
    · exact (no (eq ▸ Nat.dvd_of_mem_primeFactors qm)).elim
    exact h
  intro z dz
  exact mem_filter.mpr ⟨down z dz, fun d => no (d.trans dz)⟩

theorem emi_div (ok : emiGood P F) (hp : 0 < p)
    (cover : ∀ y ∈ X, ∃ z ∈ F, z % 3 = t ∧ y = p*z) :
    (∑ y ∈ X, (1:ℚ)/y) ≤ emiSum F t / p := by
  let A := F.filter fun z => z % 3 = t
  have sub : X ⊆ A.image (fun z => p*z) := by
    intro y ym
    obtain ⟨z, m, res, eq⟩ := cover y ym
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨m,res⟩, eq.symm⟩
  have inj : Function.Injective (fun z : ℕ => p*z) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  have cmp : (∑ y ∈ X, (1:ℚ)/y) ≤ ∑ y ∈ A.image (fun z => p*z), (1:ℚ)/y :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  apply le_trans cmp
  rw [sum_image inj.injOn, emiSum, Finset.sum_div]
  apply le_of_eq
  refine sum_congr rfl fun z zm => ?_
  have pos := (ok z (mem_filter.mp zm).1).1
  rw [Nat.cast_mul]
  field_simp

theorem emi_split (ok : emiGood (insert p P) F) (hp : 0 < p)
    (res : ∀ z : ℕ, (p%3 * (z%3))%3 = r → z%3 = t) :
    emiSum F r ≤ emiSum (emiStrip F p) r + emiSum F t / p := by
  let A := F.filter fun y => y%3 = r
  let Y := A.filter fun y => p ∣ y
  have bound : (∑ y ∈ Y, (1:ℚ)/y) ≤ emiSum F t / p := by
    apply emi_div ok hp
    intro y ym
    obtain ⟨ya, z, eq⟩ := mem_filter.mp ym
    obtain ⟨yf, yr⟩ := mem_filter.mp ya
    refine ⟨z, (ok y yf).2.2 z (by rw [eq]; exact dvd_mul_left z p), ?_, eq⟩
    apply res
    rwa [eq, Nat.mul_mod] at yr
  have same : A.filter (fun y => ¬p ∣ y) = (emiStrip F p).filter (fun y => y%3 = r) := by
    ext y
    simp only [A, emiStrip, mem_filter, and_assoc, and_comm]
  have split : (∑ y ∈ Y, (1:ℚ)/y) +
      (∑ y ∈ A.filter (fun y => ¬p ∣ y), (1:ℚ)/y) = emiSum F r :=
    sum_filter_add_sum_filter_not A (fun y => p ∣ y) _
  rw [←split, same, add_comm]
  exact add_le_add le_rfl bound

theorem emi_empty : emiCap ∅ 1 0 := by
  intro F ok
  have sub : F ⊆ ({1} : Finset ℕ) := by
    intro y ym
    obtain ⟨pos, supp, _⟩ := ok y ym
    apply mem_singleton.mpr
    by_contra ne
    obtain ⟨q, pr, dv⟩ := Nat.exists_prime_and_dvd ne
    have bad : q ∈ (∅ : Finset ℕ) := supp (Nat.mem_primeFactors.mpr ⟨pr, dv, pos.ne'⟩)
    simp at bad
  have base (r : ℕ) : emiSum F r ≤ emiSum {1} r := by
    unfold emiSum
    apply sum_le_sum_of_subset_of_nonneg
    · intro y ym
      exact mem_filter.mpr ⟨sub (mem_filter.mp ym).1, (mem_filter.mp ym).2⟩
    intro y _ _
    positivity
  exact ⟨(base 1).trans (by norm_num [emiSum, Finset.sum_filter]), (base 2).trans (by norm_num [emiSum, Finset.sum_filter])⟩

theorem emi_same (hp : 0 < p) (pr : p%3 = 1) (prev : emiCap P a b)
    (step : ∀ x y : ℚ, x ≤ a + x/p → y ≤ b + y/p → x ≤ u ∧ y ≤ v) :
    emiCap (insert p P) u v := by
  intro F ok
  obtain ⟨lo, hi⟩ := prev _ (emi_strip ok)
  apply step
  · exact (emi_split (r := 1) (t := 1) ok hp
      (by intro z h; rw [pr] at h; omega)).trans (add_le_add lo le_rfl)
  exact (emi_split (r := 2) (t := 2) ok hp
    (by intro z h; rw [pr] at h; omega)).trans (add_le_add hi le_rfl)

theorem emi_swap (hp : 0 < p) (pr : p%3 = 2) (prev : emiCap P a b)
    (step : ∀ x y : ℚ, x ≤ a + y/p → y ≤ b + x/p → x ≤ u ∧ y ≤ v) :
    emiCap (insert p P) u v := by
  intro F ok
  obtain ⟨lo, hi⟩ := prev _ (emi_strip ok)
  apply step
  · exact (emi_split (r := 1) (t := 2) ok hp
      (by intro z h; rw [pr] at h; omega)).trans (add_le_add lo le_rfl)
  exact (emi_split (r := 2) (t := 1) ok hp
    (by intro z h; rw [pr] at h; omega)).trans (add_le_add hi le_rfl)

/-- Keep separate bounds in the two nonzero residue classes. -/
theorem emi_cap : emiCap (insert 2 (eldA false false))
    (40270444577/25546959360) (24798977137/25546959360) := by
  have h79 : emiCap (insert 79 ∅) (79/78) 0 := by
    apply emi_same (p := 79) (by decide) (by decide) emi_empty
    intro x y hx hy
    norm_num at hx hy
    constructor <;> linarith only [hx, hy]
  have h53 : emiCap {53,79} (221911/219024) (4187/219024) := by
    apply emi_swap (p := 53) (by decide) (by decide) h79
    intro x y hx hy
    norm_num at hx hy
    constructor <;> linarith only [hx, hy]
  have h19 : emiCap {19,53,79} (4216309/3942432) (79553/3942432) := by
    apply emi_same (p := 19) (by decide) (by decide) h53
    intro x y hx hy
    norm_num at hx hy
    constructor <;> linarith only [hx, hy]
  have h17 : emiCap {17,19,53,79} (609932851/567710208) (47334035/567710208) := by
    apply emi_swap (p := 17) (by decide) (by decide) h19
    intro x y hx hy
    norm_num at hx hy
    constructor <;> linarith only [hx, hy]
  have h11 : emiCap {11,17,19,53,79} (18580637339/17031306240) (3109169899/17031306240) := by
    apply emi_swap (p := 11) (by decide) (by decide) h17
    intro x y hx hy
    norm_num at hx hy
    constructor <;> linarith only [hx, hy]
  rw [show eldA false false = {11,17,19,53,79} by decide]
  apply emi_swap (p := 2) (by decide) (by decide) h11
  intro x y hx hy
  norm_num at hx hy
  constructor <;> linarith only [hx, hy]

theorem emi_euler (F : Finset ℕ)
    (h : ∀ y ∈ F, 0 < y ∧ y % 6 = 2 ∧ y.primeFactors ⊆ insert 2 (eldA false false)) :
    (∑ y ∈ F, (1:ℚ)/y) ≤ 40270444577/51093918720 := by
  let X := F.biUnion Nat.divisors
  have ok : emiGood (insert 2 (eldA false false)) X := by
    intro y ym
    obtain ⟨x, xm, yx⟩ := mem_biUnion.mp ym
    obtain ⟨dv, nz⟩ := Nat.mem_divisors.mp yx
    refine ⟨Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero nz),
      (Nat.primeFactors_mono dv nz).trans (h x xm).2.2, ?_⟩
    intro z dz
    exact mem_biUnion.mpr ⟨x, xm, Nat.mem_divisors.mpr ⟨dz.trans dv, nz⟩⟩
  have cover : ∀ y ∈ F, ∃ z ∈ X, z%3 = 1 ∧ y = 2*z := by
    intro y ym
    obtain ⟨pos, rem, _⟩ := h y ym
    obtain ⟨z, eq⟩ := (show 2 ∣ y by omega)
    have dv : z ∣ y := by rw [eq]; exact dvd_mul_left z 2
    exact ⟨z, mem_biUnion.mpr ⟨y, ym, Nat.mem_divisors.mpr ⟨dv, pos.ne'⟩⟩, by omega, eq⟩
  have low := emi_div ok (by decide : 0 < 2) cover
  have high := div_le_div_of_nonneg_right (emi_cap X ok).1 (by norm_num : (0:ℚ) ≤ 2)
  exact low.trans (high.trans (by norm_num))

#print axioms emi_strip
#print axioms emi_div
#print axioms emi_split
#print axioms emi_empty
#print axioms emi_same
#print axioms emi_swap
#print axioms emi_cap
#print axioms emi_euler

end FiveSeedForest
