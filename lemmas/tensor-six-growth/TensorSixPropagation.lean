import TensorCountNecessary
import TensorSixGrowth

namespace TensorSixGrowth
open CriticalTensor

/-- Adding zero rank-one points preserves the spanning condition. -/
theorem spans_mono {a b c r n : ℕ} (hr : r≤n) (s : Spans a b c r) : Spans a b c n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨x,y,z,h⟩ := s
  let pad {q : ℕ} (f : Fin r → Fin q → ℂ) : Fin (r+d) → Fin q → ℂ :=
    Fin.addCases f (fun _ _ => 0)
  refine ⟨pad x,pad y,pad z,?_⟩
  intro T
  obtain ⟨u,v,w,eq⟩ := h T
  refine ⟨pad u,pad v,pad w,?_⟩
  intro i j k
  rw [eq i j k,Fin.sum_univ_add]
  simp [pad]

/-- The exact necessary dimension bound handles the single-point change at size twenty. -/
theorem propagation_of_all
    (allSizes : ∀ m : ℕ, 6≤m → Spans 6 m (m+1) (6*m*(m+1) ⌈/⌉ (2*m+5)))
    {m r : ℕ} (hm : 6≤m) (s : Spans 6 m (m+1) r) : Spans 6 (m+2) (m+2+1) (r+6) := by
  have count : 6*m*(m+1) ⌈/⌉ (2*m+5) ≤ r := by
    obtain ⟨b,rfl⟩ : ∃ b, m=b+1 := ⟨m-1,by omega⟩
    have dim := necessary (a:=5) (b:=b) (c:=b+1+1) s
    apply (ceilDiv_le_iff_le_mul (by omega : 0<2*(b+1)+5)).mpr
    calc
      6*(b+1)*(b+1+1) ≤ r*(5+b+(b+1+1)) := dim
      _ = (2*(b+1)+5)*r := by ring
  apply spans_mono _ (allSizes (m+2) (by omega))
  by_cases h20 : m<20
  · rw [count_early m hm h20] at count
    by_cases next : m+2<20
    · rw [count_early (m+2) (by omega) next]; omega
    · rw [count_late (m+2) (by omega)]; omega
  · rw [count_late m (by omega)] at count
    rw [count_late (m+2) (by omega)]; omega

#print axioms propagation_of_all
end TensorSixGrowth
