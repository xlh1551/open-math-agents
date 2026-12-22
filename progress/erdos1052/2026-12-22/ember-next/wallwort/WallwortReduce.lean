import WallwortMinimal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S : Finset ℕ} {W C : ℤ} {c : ℕ → ℤ}

def wwValue (c : ℕ → ℤ) (i : ℕ) : ℤ := 2^i*c i

theorem ww_partial (L : ℕ) (C : ℤ) (c : ℕ → ℤ) :
    xerPartial C c L=C+∑ i ∈ xerSupport L c, wwValue c i := by
  unfold xerPartial
  congr 1
  symm
  apply sum_subset (show xerSupport L c ⊆ range L from filter_subset _ _)
  intro i hi n
  have eq : c i=0 := by
    by_contra no
    exact n (mem_filter.mpr ⟨hi,no⟩)
  simp [wwValue,eq]

theorem ww_reduce (bad : PoppyBad e d) (room : XerRoom e d p) (len : L=bayWidth d-bayHeight d)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i<L, |c i|≤2^p)
    (dvd : (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C c L) :
    ∃ S ⊆ xerSupport L c, WwNonzero S (wwValue c) ∧
      XerMarked L (xerSpan e d p) S ∧
      (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-(C+∑ i ∈ S, wwValue c i) := by
  obtain ⟨S,sub,eq,nz⟩ := ww_minimal (xerSupport L c) (wwValue c)
  rw [ww_partial,←eq] at dvd
  let c' := fun i => if i ∈ S then c i else (0:ℤ)
  have sup : xerSupport L c'=S := by
    ext i
    constructor
    · intro hi
      by_contra no
      exact (mem_filter.mp hi).2 (by simp [c',no])
    intro hi
    obtain ⟨rng,ne⟩ := mem_filter.mp (sub hi)
    exact mem_filter.mpr ⟨rng,by simpa only [c',if_pos hi] using ne⟩
  have size : ∀ i<L, |c' i|≤2^p := by
    intro i hi
    by_cases h : i∈S
    · simpa [c',h] using coeff i hi
    simp only [c',if_neg h,abs_zero]
    positivity
  have val : xerPartial C c' L=C+∑ i ∈ S, wwValue c i := by
    rw [ww_partial,sup]
    congr 1
    exact sum_congr rfl fun i hi => by simp only [wwValue,c',if_pos hi]
  refine ⟨S,sub,nz,?_,dvd⟩
  rw [←sup]
  exact xer_sparse bad room len pos odd bound start size (by rwa [val])

#print axioms ww_partial
#print axioms ww_reduce

end FiveSeedForest
