import TensorThinChartStep

/-! H2 and its chart wording are copied from the accepted fixed-slice
reduction #34270. The chart equivalence is by mattdorman. -/
namespace TensorThinTarget
open TensorFixedSlice TensorCertifiedChart TensorUniformThinBorders

def H2 : Prop :=
  let rank (n m : ℕ) := n*m*(m+1) ⌈/⌉ (2*m+n-1)
  let Q (n m : ℕ) : Prop :=
    let a := n-1
    let b := m-1
    let c := m+1
    let d := rank n m-c
    let P := Fin c ⊕ Fin d
    ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
      let dx (k : Fin c) (t : P) (i : Fin a) := x t i-x (.inl k) i
      let dy (k : Fin c) (t : P) (j : Fin b) := y t j-y (.inl k) j
      let V (k : Fin c) := Submodule.span ℂ (Set.range (fun (t : P) (ij : Fin a × Fin b) =>
        dx k t ij.1*dy k t ij.2))
      Function.Surjective (fun (uv : (Fin d → Fin a → ℂ) × (Fin d → Fin b → ℂ)) (k : Fin c) =>
        (V k).mkQ (∑ t : Fin d, z t k • fun ij : Fin a × Fin b =>
          uv.1 t ij.1*dy k (.inr t) ij.2 + dx k (.inr t) ij.1*uv.2 t ij.2))
  ∀ n m : ℕ, 7 ≤ n → n ≤ m → rank n (m+2)=rank n m+n → Q n m → Q n (m+2)

def registeredChart (n m : ℕ) : Prop :=
  let rank (n m : ℕ) := expected n m
    let a := n-1
    let b := m-1
    let c := m+1
    let d := rank n m-c
    let P := Fin c ⊕ Fin d
    ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
      let dx (k : Fin c) (t : P) (i : Fin a) := x t i-x (.inl k) i
      let dy (k : Fin c) (t : P) (j : Fin b) := y t j-y (.inl k) j
      let V (k : Fin c) := Submodule.span ℂ (Set.range (fun (t : P) (ij : Fin a × Fin b) =>
        dx k t ij.1*dy k t ij.2))
      Function.Surjective (fun (uv : (Fin d → Fin a → ℂ) × (Fin d → Fin b → ℂ)) (k : Fin c) =>
        (V k).mkQ (∑ t : Fin d, z t k • fun ij : Fin a × Fin b =>
          uv.1 t ij.1*dy k (.inr t) ij.2 + dx k (.inr t) ij.1*uv.2 t ij.2))


theorem identifies_chart (n m : ℕ) (hm : 0<m) :
    registeredChart n m ↔ chartAt (n-1) (m-1) (expected n m) := by
  obtain ⟨b,rfl⟩ : ∃ b, m=b+1 := ⟨m-1,by omega⟩
  rfl

/-- Two borders at each fixed slice count discharge the whole second
hypothesis, including every middle dimension. -/
theorem h2_of_pairs (pairs : ∀ n, 7≤n → ∃ b, b≤n ∧ n-3≤2*b ∧ Pair (n-3) b) : H2 := by
  intro n m hn hm jump chart
  change expected n (m+2)=expected n m+n at jump
  change registeredChart n m at chart
  change registeredChart n (m+2)
  obtain ⟨b,lo,hb,pair⟩ := pairs n hn
  have eq : n-3+3=n := by omega
  have step := regular_chart_growth (a:=n-3) (m:=m) (by omega) hb pair (by omega)
    (by omega) (by simpa only [eq] using jump)
  rw [eq,show n-3+2=n-1 by omega] at step
  apply (identifies_chart n (m+2) (by omega)).mpr
  rw [show m+2-1=m+1 by omega]
  exact step ((identifies_chart n m (by omega)).mp chart)

end TensorThinTarget
#print axioms TensorThinTarget.identifies_chart
#print axioms TensorThinTarget.h2_of_pairs
