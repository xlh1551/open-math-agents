import CarnationTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q m v A B k w h x r s : ℕ} {S : Finset ℕ}

def CtnGap (A B k w : ℕ) : Prop :=
  A < B ∧ ((B-A)*(2^50+1) ≤ 19*B ∨ ∃ u : ℕ, w ≤ u ∧ A*(u+1) ≤ B*u ∧
    ((B-A)*(2^50+1)-19*B)*(u+1) ≤ k*B*(2^50+1))

theorem ctn_contra {a b c d : ℕ} (gap : CtnGap A B k w)
    (bp : 0 < b) (low : a*B ≤ b*A) (high : A*d ≤ B*c)
    (test : b ≤ a ∨ (0 < (d-c)*(2^50+1)-19*d ∧
      k*d*(2^50+1) < ((d-c)*(2^50+1)-19*d)*(max w ((b-1)/(b-a))+1))) : False := by
  let Q : ℕ := 2^50+1
  let g := (d-c)*Q-19*d
  obtain ⟨ab, near⟩ := gap
  have pos : 0 < B := (Nat.zero_le A).trans_lt ab
  have lt : a < b :=
    Nat.lt_of_mul_lt_mul_right (low.trans_lt (Nat.mul_lt_mul_of_pos_left ab bp))
  obtain ⟨good, cut⟩ := test.resolve_left lt.not_ge
  change 0 < g at good
  change k*d*Q < g*(max w ((b-1)/(b-a))+1) at cut
  have sep : g+19*d = (d-c)*Q := Nat.sub_add_cancel (by unfold g at good; omega)
  have cd : c < d := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad, zero_mul] at sep
    omega
  have cmp : g*B+19*B*d ≤ (B-A)*Q*d := by
    linarith only [congrArg (fun z : ℕ => z*B) sep,
      congrArg (fun z : ℕ => z*B*Q) (Nat.sub_add_cancel cd.le),
      congrArg (fun z : ℕ => z*Q*d) (Nat.sub_add_cancel ab.le),
      Nat.mul_le_mul_right Q high]
  rcases near with tight | ⟨u, bound, left, right⟩
  · have gp := Nat.mul_pos good pos
    change (B-A)*Q ≤ 19*B at tight
    linarith only [cmp, gp, Nat.mul_le_mul_right d tight]
  have lower : a*(u+1) ≤ b*u := by
    apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [Nat.mul_le_mul_right (u+1) low, Nat.mul_le_mul_left b left]
  have floor : (b-1)/(b-a) ≤ u := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt lt)).mpr
    have h : b ≤ (u+1)*(b-a) := by
      linarith only [lower, congrArg (fun z : ℕ => (u+1)*z) (Nat.sub_add_cancel lt.le)]
    exact lt_of_lt_of_le (by omega : b-1 < b) h
  have cmp' : g*B ≤ ((B-A)*Q-19*B)*d := by
    rw [Nat.sub_mul ((B-A)*Q) (19*B) d]
    exact Nat.le_sub_of_add_le cmp
  change ((B-A)*Q-19*B)*(u+1) ≤ k*B*Q at right
  have step := Nat.mul_le_mul_left g (Nat.succ_le_succ (max_le bound floor))
  have bad := Nat.mul_lt_mul_of_pos_right (cut.trans_le step) pos
  linarith only [bad, Nat.mul_le_mul_right (u+1) cmp', Nat.mul_le_mul_right d right]

theorem ctn_estimate (sp : 0 < s)
    (mode : (h=121 ∧ x=121) ∨ (h=11^6 ∧ h≤x))
    (test : ctnTest r s k h w) (gap : CtnGap (r*(x+1)) (s*x) k w) : False := by
  unfold ctnTest at test
  rcases mode with ⟨rfl, rfl⟩ | ⟨rfl, hx⟩
  · simp only [if_true] at test
    exact ctn_contra gap (by positivity) (by apply le_of_eq; ring)
      (by apply le_of_eq; ring) test
  simp only [if_neg (by decide : (11:ℕ)^6 ≠ 121), mul_one] at test
  apply ctn_contra gap _ _ _ test
  · exact sp
  · linarith only [Nat.zero_le (s*r)]
  linarith only [Nat.mul_le_mul_left (r*s) hx]

#print axioms ctn_contra
#print axioms ctn_estimate

end FiveSeedForest
