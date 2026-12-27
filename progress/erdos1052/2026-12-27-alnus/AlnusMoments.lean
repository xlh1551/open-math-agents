import AlnusWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H J K L M N P δ R T X Y a b c d h i j k m n p q r s t u v w x y : ℕ} {z : ℕ×ℕ} {S : Finset (ℕ×ℕ)}

theorem aln_mean (hs : AlnHits M δ p S) (large : 3<p) :
    ∑ z∈alnBox p, alnW p S z = 0 := by
  have eq := aln_formula hs large (fun x => x)
  rw [eq]
  linarith only [(aln_density large).2.2]

theorem aln_square (hs : AlnHits M δ p S) (large : 3<p) :
    ∑ z∈alnBox p, (alnW p S z)^2 = (p:ℚ)^2*alnDensity p*(1-alnDensity p) := by
  have eq := aln_formula hs large (fun x => x^2)
  rw [eq,←(aln_density large).2.2]
  ring

theorem aln_absolute (hs : AlnHits M δ p S) (large : 3<p) :
    ∑ z∈alnBox p, |alnW p S z| = 2*(p:ℚ)^2*alnDensity p*(1-alnDensity p) := by
  obtain ⟨lo,hi,vol⟩ := aln_density large
  have eq := aln_formula hs large (fun x => |x|)
  rw [eq,abs_of_pos lo,abs_of_nonpos (sub_nonpos.mpr hi),←vol]
  ring

theorem aln_bounds (hs : AlnHits M δ p S) (large : 3<p) :
    (∑ z∈alnBox p, (alnW p S z)^2) ≤ (p:ℚ)^2*alnDensity p ∧
    (∑ z∈alnBox p, (alnW p S z)^2) ≤ (p:ℚ) ∧
    (∑ z∈alnBox p, |alnW p S z|) ≤ 2*(p:ℚ) := by
  obtain ⟨lo,hi,vol⟩ := aln_density large
  have sq : (p:ℚ)^2*alnDensity p*(1-alnDensity p)≤(p:ℚ)^2*alnDensity p :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  rw [aln_square hs large,aln_absolute hs large]
  exact ⟨sq,by linarith,by linarith⟩

#print axioms aln_mean
#print axioms aln_square
#print axioms aln_absolute
#print axioms aln_bounds

end FiveSeedForest
