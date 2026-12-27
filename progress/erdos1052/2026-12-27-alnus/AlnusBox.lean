import AlnusAffine

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {q N k : ℕ} {f : ℕ×ℕ → ℚ}

def AlnPeriodic (q : ℕ) (f : ℕ×ℕ → ℚ) : Prop :=
  ∀ ⦃x y : ℕ×ℕ⦄, x.1 ≡ y.1 [MOD q] → x.2 ≡ y.2 [MOD q] → f x=f y

theorem aln_line {g : ℕ → ℚ} (per : ∀ i j : ℕ, i ≡ j [MOD q] → g i=g j) (k : ℕ) :
    ∑ i∈range (k*q),g i=(k:ℚ)*∑ i∈range q,g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step (j : ℕ) : g (k*q+j)=g j := per _ _ (Nat.add_modEq_right_iff.mpr (dvd_mul_left q k))
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp only [step]

theorem aln_repeat (per : AlnPeriodic q f) (k : ℕ) :
    ∑ z∈alnBox (k*q),f z=(k:ℚ)^2*∑ z∈alnBox q,f z := by
  have row (i : ℕ) : ∑ j∈range (k*q),f (i,j)=(k:ℚ)*∑ j∈range q,f (i,j) := by
    apply aln_line (g:=fun j => f (i,j))
    intro a b same
    exact per (Nat.ModEq.refl i) same
  have col : ∀ i j : ℕ, i ≡ j [MOD q] →
      (∑ y∈range q,f (i,y))=∑ y∈range q,f (j,y) := by
    intro i j same
    exact sum_congr rfl fun y _ => per same (Nat.ModEq.refl y)
  simp only [alnBox,sum_product,row]
  rw [←mul_sum,aln_line (g:=fun i => ∑ y∈range q,f (i,y)) col k,pow_two,mul_assoc]

theorem aln_box_mono (nn : ∀ z,0≤f z) (le : k≤N) :
    ∑ z∈alnBox k,f z ≤ ∑ z∈alnBox N,f z := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => nn z)
  intro z hz
  have h := mem_product.mp hz
  exact mem_product.mpr ⟨mem_range.mpr ((mem_range.mp h.1).trans_le le),
    mem_range.mpr ((mem_range.mp h.2).trans_le le)⟩

-- Compare two nonnegative functions on the inner and outer complete squares.
theorem aln_boundary (per : AlnPeriodic q f) (low : k*q≤N) (high : N≤(k+1)*q) :
    ∑ z∈alnBox N,f z ≤ (k:ℚ)^2*(∑ z∈alnBox q,f z)+(2*(k:ℚ)+1)*(∑ z∈alnBox q,|f z|) := by
  let g := fun z => |f z|
  let h := fun z => |f z|-f z
  have gp : AlnPeriodic q g := by
    intro x y one two
    exact congrArg (fun a : ℚ => |a|) (per one two)
  have hp : AlnPeriodic q h := by
    intro x y one two
    exact congrArg (fun a : ℚ => |a|-a) (per one two)
  have outer := aln_box_mono (f:=g) (fun _ => abs_nonneg _) high
  have inner := aln_box_mono (f:=h) (fun _ => sub_nonneg.mpr (le_abs_self _)) low
  rw [aln_repeat gp,Nat.cast_add,Nat.cast_one] at outer
  rw [aln_repeat hp] at inner
  unfold g at outer
  unfold h at inner
  rw [sum_sub_distrib,sum_sub_distrib] at inner
  linarith only [outer,inner]

#print axioms aln_line
#print axioms aln_repeat
#print axioms aln_box_mono
#print axioms aln_boundary

end FiveSeedForest
