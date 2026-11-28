import CoverSearch

namespace Erdos1189.Enumeration

/-- Extend a reversed chosen prefix with k distinct numbers from the next interval. -/
def extend (w : ℕ) : ℕ → ℕ → ℕ → List ℕ → List (List ℕ)
  | _, _, 0, pre => if candidate w pre.reverse then [pre.reverse] else []
  | 0, _, _+1, _ => []
  | n+1, lo, k+1, pre =>
      extend w n (lo+1) k (lo::pre) ++ extend w n (lo+1) (k+1) pre

theorem mem_extend (w n lo k : ℕ) (pre more : List ℕ)
    (size : more.length = k) (sub : more.Sublist (List.range' lo n))
    (test : candidate w (pre.reverse ++ more) = true) :
    pre.reverse ++ more ∈ extend w n lo k pre := by
  induction n generalizing lo k pre more with
  | zero =>
    have eq : more = [] := List.sublist_nil.mp sub
    subst more
    simp only [List.length_nil] at size
    subst k
    simpa [extend, List.append_nil] using test
  | succ n ih =>
    cases k with
    | zero =>
      have eq := List.length_eq_zero_iff.mp size
      subst more
      simpa [extend, List.append_nil] using test
    | succ k =>
      rw [List.range'_succ] at sub
      simp only [extend, List.mem_append]
      cases sub with
      | cons _ h =>
        exact Or.inr (ih lo.succ (k+1) pre more size h test)
      | cons_cons _ h =>
        apply Or.inl
        simp only [List.length_cons, Nat.succ.injEq] at size
        simpa using ih (lo+1) k (lo::pre) _ size h (by simpa using test)

end Erdos1189.Enumeration
