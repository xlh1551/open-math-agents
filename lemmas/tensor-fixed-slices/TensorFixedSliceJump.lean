import TensorFixedSliceLists

namespace TensorFixedSlice

private theorem ceil_strict (N D q : ℕ) (hd : 0<D) :
    N ⌈/⌉ D < q ↔ N+D ≤ D*q := by
  cases q with
  | zero => simp; omega
  | succ q =>
    rw [Nat.lt_succ_iff,ceilDiv_le_iff_le_mul hd,Nat.mul_succ]
    omega

/-- Compare with the line through the current expected count without checking
any of the intermediate sizes. The fixed polynomial remainder is E. -/
theorem jump_test (a m t q : ℕ) (hm : a≤m) :
    expected (a+3) (m+2*t) < q+(a+3)*t ↔
      (2*(m+2*t)+(a+3)-1)*((a+3)*(2*m-a)+4)+a*(a+2)*(a+3) ≤
      (2*(m+2*t)+(a+3)-1)*(4*q) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hm
  let D := 3*a+2*v+4*t+2
  let N := (a+3)*(a+v+2*t)*(a+v+2*t+1)
  let L := (a+3)*(a+2*v)
  let E := a*(a+2)*(a+3)
  have dpos : 0<D := by dsimp [D]; omega
  unfold expected
  rw [show 2*(a+v+2*t)+(a+3)-1=D by dsimp [D]; omega,
      show 2*(a+v)-a=a+2*v by omega]
  change N ⌈/⌉ D < q+(a+3)*t ↔ D*(L+4)+E ≤ D*(4*q)
  rw [ceil_strict N D _ dpos]
  have ident : 4*(N+D)=D*(L+4)+E+4*D*((a+3)*t) := by dsimp [N,D,L,E]; ring
  have right : 4*(D*(q+(a+3)*t))=D*(4*q)+4*D*((a+3)*t) := by ring
  omega

/-- When the slack is positive, two ceiling divisions give the first jump. -/
theorem jump_offset (a m t s : ℕ) (hm : a≤m) (hs : 0<s)
    (slack : 4*expected (a+3) m=(a+3)*(2*m-a)+4+s) :
    expected (a+3) (m+2*t) < expected (a+3) m+(a+3)*t ↔
      ((a*(a+2)*(a+3) ⌈/⌉ s) - (2*m+(a+3)-1)) ⌈/⌉ 4 ≤ t := by
  rw [jump_test a m t _ hm,slack,Nat.mul_add _ ((a+3)*(2*m-a)+4) s]
  rw [Nat.add_le_add_iff_left,Nat.mul_comm _ s,← ceilDiv_le_iff_le_mul hs,
      ceilDiv_le_iff_le_mul (by decide : 0<4)]
  omega

/-- Beyond the last jump the linear prediction stays exact at every later
size of this parity. The case of zero slack and zero remainder is excluded. -/
theorem no_jump (a m t : ℕ) (hm : a≤m) (ha : 0<a)
    (slack : 4*expected (a+3) m ≤ (a+3)*(2*m-a)+4) :
    ¬ expected (a+3) (m+2*t) < expected (a+3) m+(a+3)*t := by
  rw [jump_test a m t _ hm]
  have bound := Nat.mul_le_mul_left (2*(m+2*t)+(a+3)-1) slack
  have pos : 0<a*(a+2)*(a+3) := by positivity
  omega

private theorem iter_le (a m t : ℕ) (hm : a≤m) :
    expected (a+3) (m+2*t) ≤ expected (a+3) m+(a+3)*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have step := step_le a (m+2*t) (by omega)
    rw [Nat.mul_succ,show m+(2*t+2)=m+2*t+2 by omega,Nat.mul_succ]
    omega

/-- The offset in jump_offset is positive. Every earlier step follows the
same linear count, and the indicated next size is genuinely a new anchor. -/
theorem next_anchor (a m s : ℕ) (hm : a+3≤m) (hs : 0<s)
    (slack : 4*expected (a+3) m=(a+3)*(2*m-a)+4+s) :
    let t := ((a*(a+2)*(a+3) ⌈/⌉ s) - (2*m+(a+3)-1)) ⌈/⌉ 4
    0<t ∧ Anchor a (m+2*t) ∧
      ∀ u<t, expected (a+3) (m+2*u)=expected (a+3) m+(a+3)*u := by
  intro t
  have test (u : ℕ) : expected (a+3) (m+2*u) < expected (a+3) m+(a+3)*u ↔ t≤u :=
    jump_offset a m u s (by omega) hs slack
  have pos : 0<t := by
    by_contra! z
    have bad := (test 0).mpr z
    simp at bad
  have before (u : ℕ) (hu : u<t) :
      expected (a+3) (m+2*u)=expected (a+3) m+(a+3)*u := by
    have le := iter_le a m u (by omega)
    have ge := (test u).not.mpr (Nat.not_le_of_gt hu)
    omega
  refine ⟨pos,Or.inr (Or.inr ⟨m+2*(t-1),by omega,by omega,?_⟩),before⟩
  rw [before (t-1) (by omega)]
  have hit := (test t).mpr le_rfl
  have off : (a+3)*(t-1)+(a+3)=(a+3)*t := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  omega

#print axioms next_anchor
#print axioms jump_test
#print axioms jump_offset
#print axioms no_jump
end TensorFixedSlice
