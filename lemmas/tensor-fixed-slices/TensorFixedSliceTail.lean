import TensorSixPropagation

/-! Uniform finite reduction for consecutive formats. The growth and width-two
crossing results are by mattdorman (project PR #13485). Friedland posed the
generic rank problem. The ceiling formula and the finite cutoff below are by xlh1551. -/
namespace TensorFixedSlice
open CriticalTensor

def expected (n m : ℕ) : ℕ := n*m*(m+1) ⌈/⌉ (2*m+n-1)

/-- If 4N=DL+E with 0≤E≤D, rounding N/D needs only the four residue classes of L. -/
private theorem short_remainder {N D L E : ℕ} (hD : 0<D) (hE : E≤D)
    (identity : 4*N=D*L+E) :
    N ⌈/⌉ D = (L+(if E=0 then 0 else 1)) ⌈/⌉ 4 := by
  have same (q : ℕ) :
      N ⌈/⌉ D ≤ q ↔ (L+(if E=0 then 0 else 1)) ⌈/⌉ 4 ≤ q := by
    rw [ceilDiv_le_iff_le_mul hD,ceilDiv_le_iff_le_mul (by decide : 0<4)]
    have scale : N≤D*q ↔ D*L+E≤D*(4*q) := by
      rw [← identity,show D*(4*q)=4*(D*q) by ring]
      omega
    rw [scale]
    by_cases e : E=0
    · simp [e,hD]
    · simp only [if_neg e]
      constructor
      · intro le
        by_contra! bad
        have off := Nat.mul_le_mul_left D (show 4*q≤L by omega)
        omega
      · intro le
        calc
          D*L+E ≤ D*(L+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
          _ ≤ D*(4*q) := Nat.mul_le_mul_left D le
  exact le_antisymm ((same _).mpr le_rfl) ((same _).mp le_rfl)

/-- Here n=a+3. The remainder in polynomial division depends only on n. -/
theorem eventual_formula (a m : ℕ) (hm : a≤m)
    (cut : a*(a+2)*(a+3) ≤ 2*m+(a+3)-1) :
    expected (a+3) m =
      ((a+3)*(2*m-a)+(if a*(a+2)*(a+3)=0 then 0 else 1)) ⌈/⌉ 4 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold expected
  apply short_remainder (by omega) cut
  rw [show 2*(a+v)-a=a+2*v by omega,show 2*(a+v)+(a+3)-1=3*a+2*v+2 by omega]
  ring

/-- In the stable regime, growing both longer sides by 2t adds exactly nt points. -/
theorem tail_count (a m t : ℕ) (hm : a≤m)
    (cut : a*(a+2)*(a+3) ≤ 2*m+(a+3)-1) :
    expected (a+3) (m+2*t) = expected (a+3) m + (a+3)*t := by
  rw [eventual_formula a m hm cut,eventual_formula a (m+2*t) (by omega) (by omega)]
  have step : 2*(m+2*t)-a=2*m-a+4*t := by omega
  rw [step,Nat.mul_add,show (a+3)*(4*t)=4*((a+3)*t) by ring]
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

/-- For each fixed n≥3 only finitely many seeds and two borders are needed:
verify every size up to K+1 and a width-two border at each of K and K+1.
Any K satisfying the displayed explicit bound works. -/
theorem finite_reduction (a K : ℕ) (start : a+3≤K)
    (cut : a*(a+2)*(a+3) ≤ 2*K+(a+3)-1)
    (seeds : ∀ m : ℕ, a+3≤m → m≤K+1 → Spans (a+3) m (m+1) (expected (a+3) m))
    (borders : ∀ m : ℕ, (m=K ∨ m=K+1) →
      RectBorder (a+3) m (m+1) 2 (expected (a+3) m) (a+3))
    (m : ℕ) (hm : a+3≤m) : Spans (a+3) m (m+1) (expected (a+3) m) := by
  by_cases early : m≤K+1
  · exact seeds m hm early
  let d := K+(m-K)%2
  let t := (m-K)/2
  have choices : d=K ∨ d=K+1 := by dsimp [d]; omega
  have decomp : m=d+2*t := by dsimp [d,t]; omega
  have hbase := seeds d (by rcases choices with q|q <;> omega) (by rcases choices with q|q <;> omega)
  have hborder := borders d choices
  have result := grow_rect (a+3) d (d+1) 2 (expected (a+3) d) (a+3) t hbase hborder
    (cross_width_two (a+3) (by omega))
  have steady := tail_count a d t (by rcases choices with q|q <;> omega)
    (by rcases choices with q|q <;> omega)
  rw [decomp,steady,show d+2*t+1=d+1+2*t by omega]
  exact result

#print axioms eventual_formula
#print axioms tail_count
#print axioms finite_reduction
end TensorFixedSlice
