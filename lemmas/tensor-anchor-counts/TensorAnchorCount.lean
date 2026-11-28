import TensorAnchorBudget

namespace TensorFixedSlice

private theorem shift_ceil (num den k : ℕ) (hd : 0<den) :
    (num+k*den) ⌈/⌉ den = num ⌈/⌉ den+k := by
  simp only [Nat.ceilDiv_eq_add_pred_div]
  rw [show num+k*den+den-1=num+den-1+k*den by omega,Nat.add_mul_div_right _ _ hd]

private theorem round_monotone {u v d e : ℕ} (hd : 0<d) (he : 0<e)
    (cmp : u*e ≤ v*d) : u ⌈/⌉ d ≤ v ⌈/⌉ e := by
  apply (ceilDiv_le_iff_le_mul hd).mpr
  apply (mul_le_mul_iff_left₀ he).mp
  have cap : v ≤ e*(v ⌈/⌉ e) := (ceilDiv_le_iff_le_mul he).mp le_rfl
  calc
    u*e ≤ v*d := cmp
    _ ≤ (e*(v ⌈/⌉ e))*d := Nat.mul_le_mul_right d cap
    _ = (d*(v ⌈/⌉ e))*e := by ring

def crossSize (a m : ℕ) : ℕ := (2*m+(a+3)-1)*(2*(m+2)+(a+3)-1)

/-- The exact difference of two unrounded tangent counts, relative to the
linear step, is the fixed numerator divided by crossSize. -/
theorem saving_transition (a m : ℕ) (hm : a≤m) :
    (crossSize a m ≤ a*(a+2)*(a+3) → 1 ≤ saving a m) ∧
    (a*(a+2)*(a+3) ≤ crossSize a m → saving a m ≤ 1) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hm
  let m := a+v
  let n := a+3
  let d := 2*m+n-1
  let e := 2*(m+2)+n-1
  let u := n*m*(m+1)
  let z := n*(m+2)*(m+2+1)
  let rem := a*(a+2)*(a+3)
  have hd : 0<d := by dsimp [d,n]; omega
  have he : 0<e := by dsimp [e,n]; omega
  have balance : (u+n*d)*e=z*d+rem := by
    dsimp [u,z,d,e,m,n,rem]
    ring
  change (d*e ≤ rem → 1 ≤ (u ⌈/⌉ d+n)-(z ⌈/⌉ e)) ∧
    (rem ≤ d*e → (u ⌈/⌉ d+n)-(z ⌈/⌉ e) ≤ 1)
  have zshift : (z+e) ⌈/⌉ e = z ⌈/⌉ e+1 := by simpa using shift_ceil z e 1 he
  have identity : (z+e)*d=z*d+d*e := by ring
  constructor
  · intro h
    have cmp : (z+e)*d ≤ (u+n*d)*e := by rw [identity,balance]; omega
    have rounded := round_monotone he hd cmp
    rw [zshift,shift_ceil _ _ _ hd] at rounded
    omega
  · intro h
    have cmp : (u+n*d)*e ≤ (z+e)*d := by rw [identity,balance]; omega
    have rounded := round_monotone hd he cmp
    rw [zshift,shift_ceil _ _ _ hd] at rounded
    omega

private theorem cross_mono (a : ℕ) {m p : ℕ} (h : m≤p) :
    crossSize a m ≤ crossSize a p := by
  unfold crossSize
  exact Nat.mul_le_mul (by omega) (by omega)

/-- If k is the first step at or beyond the transition, its prefix consists
entirely of strict steps. In the suffix each strict step saves exactly one. -/
theorem count_at_transition (a m k t : ℕ) (hm : a≤m)
    (early : ∀ u<k, crossSize a (m+2*u) ≤ a*(a+2)*(a+3))
    (late : a*(a+2)*(a+3) ≤ crossSize a (m+2*k)) :
    strictSteps a m (k+t) + excess a (m+2*(k+t)) = k + excess a (m+2*k) := by
  have firstCount (j : ℕ) (hj : j≤k) : strictSteps a m j = j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have sav := (saving_transition a (m+2*j) (by omega)).1 (early j (by omega))
      rw [strictSteps,if_pos (by omega),ih (by omega)]
  induction t with
  | zero => rw [Nat.add_zero,firstCount k le_rfl]
  | succ t ih =>
    have after := late.trans (cross_mono a (show m+2*k ≤ m+2*(k+t) by omega))
    have small := (saving_transition a _ (by omega : a≤m+2*(k+t))).2 after
    have budget := excess_step a (m+2*(k+t)) (by omega)
    rw [show m+2*(k+t)+2=m+2*(k+t).succ by omega] at budget
    rw [Nat.add_succ,strictSteps]
    split <;> omega

/-- The first parity step whose unrounded saving is at most one. -/
def turnStep (a m : ℕ) : ℕ :=
  ((Nat.sqrt (a*(a+2)*(a+3)+3)+1) - (2*m+a+4)) ⌈/⌉ 4

theorem turnStep_le (a m j : ℕ) : turnStep a m ≤ j ↔
    a*(a+2)*(a+3) ≤ crossSize a (m+2*j) := by
  let rem := a*(a+2)*(a+3)
  let side := 2*m+a+4+4*j
  have square : crossSize a (m+2*j)+4=side*side := by
    unfold crossSize side
    rw [show 2*(m+2*j)+(a+3)-1=2*m+a+2+4*j by omega,
        show 2*(m+2*j+2)+(a+3)-1=2*m+a+6+4*j by omega]
    ring
  change ((Nat.sqrt (rem+3)+1)-(2*m+a+4)) ⌈/⌉ 4 ≤ j ↔ _
  rw [ceilDiv_le_iff_le_mul (by decide : 0<4)]
  have cmp : Nat.sqrt (rem+3)<side ↔ rem+3<side*side := Nat.sqrt_lt
  change _ ↔ rem ≤ crossSize a (m+2*j)
  dsimp only [side] at *
  omega

/-- The eventual number of strict steps needs just a square root and two
ceiling divisions, regardless of how distant the last exceptional size is. -/
def finalCount (a m : ℕ) : ℕ :=
  turnStep a m + excess a (m+2*turnStep a m)

theorem finalCount_exact (a m t : ℕ) (hm : a≤m) (ht : turnStep a m≤t)
    (finished : a*(a+2)*(a+3) ≤ 2*(m+2*t)+(a+3)-1) :
    strictSteps a m t=finalCount a m := by
  let k := turnStep a m
  obtain ⟨u,rfl⟩ : ∃ u, t=k+u := ⟨t-k,by change k≤t at ht; omega⟩
  have before : ∀ j<k, crossSize a (m+2*j) ≤ a*(a+2)*(a+3) := by
    intro j hj
    have h := (turnStep_le a m j).not.mp (Nat.not_le_of_gt hj)
    omega
  have eq := count_at_transition a m k u hm before ((turnStep_le a m k).mp le_rfl)
  have stable : excess a (m+2*(k+u))=0 := by
    unfold excess baseline
    rw [eventual_formula a _ (by omega) finished, Nat.sub_self]
  rw [stable,Nat.add_zero] at eq
  exact eq

theorem finalCount_stable (a m : ℕ) (hm : a≤m) :
    ∃ T, ∀ t≥T, strictSteps a m t=finalCount a m := by
  refine ⟨turnStep a m+a*(a+2)*(a+3), ?_⟩
  intro t ht
  apply finalCount_exact a m t hm <;> omega

#print axioms turnStep_le
#print axioms finalCount_exact
#print axioms finalCount_stable
#print axioms saving_transition
#print axioms count_at_transition
end TensorFixedSlice
