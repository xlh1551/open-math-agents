import TensorFixedSliceExcess
import Mathlib.Data.Nat.Sqrt

namespace TensorFixedSlice

/-- The linear baseline increases by exactly n on a width-two step. -/
def excess (a m : ℕ) := expected (a+3) m - baseline a m

/-- The amount saved, relative to extending the previous witness by n points. -/
def saving (a m : ℕ) := expected (a+3) m + (a+3) - expected (a+3) (m+2)

theorem excess_step (a m : ℕ) (hm : a≤m) :
    excess a (m+2) + saving a m = excess a m := by
  have old := baseline_le a m hm
  have next := baseline_le a (m+2) (by omega)
  have step := step_le a m hm
  have line := baseline_growth a m 1 hm
  simp only [Nat.mul_one] at line
  unfold excess saving
  omega

/-- This counts strict drops on t consecutive steps of one parity. -/
def strictSteps (a m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => strictSteps a m t + if 0<saving a (m+2*t) then 1 else 0

theorem strictSteps_budget (a m t : ℕ) (hm : a≤m) :
    strictSteps a m t + excess a (m+2*t) ≤ excess a m := by
  induction t with
  | zero => simp [strictSteps]
  | succ t ih =>
    have step := excess_step a (m+2*t) (by omega)
    rw [show m+2*t+2=m+2*(t+1) by omega] at step
    simp only [strictSteps]
    split <;> omega

/-- Dividing the fixed polynomial remainder bounds the budget that can still
be spent on strict steps beyond an arbitrary middle dimension. -/
theorem excess_le_remainder (a m : ℕ) (hm : a≤m) :
    excess a m ≤ (a*(a+2)*(a+3)) ⌈/⌉ (4*(2*m+(a+3)-1)) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hm
  let n := a+3
  let m := a+v
  let den := 2*m+n-1
  let num := n*m*(m+1)
  let rem := a*(a+2)*(a+3)
  let lin := n*(2*m-a)
  let b := baseline a m
  let q := rem ⌈/⌉ (4*den)
  have hd : 0<den := by dsimp [den,m,n]; omega
  have rem_cap : rem ≤ 4*den*q := (ceilDiv_le_iff_le_mul (by omega : 0<4*den)).mp le_rfl
  have lin_cap : lin ≤ 4*b := by
    have h : lin+(if rem=0 then 0 else 1) ≤ 4*b :=
      (ceilDiv_le_iff_le_mul (by decide : 0<4)).mp (le_refl b)
    omega
  have identity : 4*num=den*lin+rem := by
    dsimp [num,den,lin,m,n,rem]
    rw [show 2*(a+v)-a=a+2*v by omega]
    ring
  have cap : 4*num ≤ 4*(den*(b+q)) := calc
    4*num = den*lin+rem := identity
    _ ≤ den*(4*b)+(4*den)*q := Nat.add_le_add (Nat.mul_le_mul_left den lin_cap) rem_cap
    _ = 4*(den*(b+q)) := by ring
  have eq : num ⌈/⌉ den ≤ b+q := (ceilDiv_le_iff_le_mul hd).mpr (by omega)
  change (num ⌈/⌉ den) - b ≤ q
  omega

theorem strictSteps_le_remainder (a m t : ℕ) (hm : a≤m) :
    strictSteps a m t ≤ (a*(a+2)*(a+3)) ⌈/⌉ (4*(2*m+(a+3)-1)) := by
  have budget := strictSteps_budget a m t hm
  have bound := excess_le_remainder a m hm
  omega

theorem saving_pos_iff (a m : ℕ) :
    0 < saving a m ↔ expected (a+3) (m+2) < expected (a+3) m + (a+3) := by
  unfold saving
  omega

private theorem split_steps (a m k t : ℕ) :
    strictSteps a m (k+t) = strictSteps a m k + strictSteps a (m+2*k) t := by
  induction t with
  | zero => simp [strictSteps]
  | succ t ih =>
    rw [Nat.add_succ, strictSteps, ih, strictSteps]
    rw [show m+2*(k+t)=m+2*k+2*t by omega, Nat.add_assoc]

private theorem le_steps (a m t : ℕ) : strictSteps a m t ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [strictSteps]; split <;> omega

/-- Count at most one new anchor per early step, then use the remaining
budget. The estimate applies to arbitrarily long parity intervals. -/
theorem strictSteps_cut (a m t k : ℕ) (hm : a≤m)
    (hcut : a*(a+2)*(a+3) ≤ 16*k*k) : strictSteps a m t ≤ 2*k := by
  by_cases short : t ≤ k
  · have := le_steps a m t
    omega
  obtain ⟨u,rfl⟩ : ∃ u, t=k+u := ⟨t-k,by omega⟩
  rw [split_steps]
  have first := le_steps a m k
  have rest := strictSteps_le_remainder a (m+2*k) u (by omega)
  have hd : 0<4*(2*(m+2*k)+(a+3)-1) := by omega
  have den : 16*k ≤ 4*(2*(m+2*k)+(a+3)-1) := by omega
  have cap := (ceilDiv_le_iff_le_mul hd).mpr (hcut.trans (Nat.mul_le_mul_right k den))
  omega

/-- With n=a+3 fixed, this bounds the number of strict steps in either parity
by twice floor(sqrt(n(n−1)(n−3))/4)+2, independently of the middle size. -/
theorem strictSteps_sqrt (a m t : ℕ) (hm : a≤m) :
    strictSteps a m t ≤ 2*(Nat.sqrt (a*(a+2)*(a+3))/4+1) := by
  let e := a*(a+2)*(a+3)
  let k := Nat.sqrt e/4+1
  have hs : Nat.sqrt e + 1 ≤ 4*k := by dsimp [k]; omega
  have h := (Nat.lt_succ_sqrt e).le.trans (Nat.mul_le_mul hs hs)
  have ee : e≤16*k*k := by
    calc
      e ≤ (4*k)*(4*k) := h
      _ = 16*k*k := by ring
  exact strictSteps_cut a m t k hm ee

#print axioms strictSteps_sqrt
#print axioms excess_step
#print axioms strictSteps_budget
#print axioms strictSteps_le_remainder
end TensorFixedSlice
