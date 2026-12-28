import Meadowsweet53Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- Use divisibility tests at the five recorded exponents, then convert
those tests to the actual factorization in the paid price. -/
def mswDebit (x : MttRow) : ℚ :=
  llpRate 11^x.p * (llpRate 17^x.q * (llpRate 19^x.r *
    (llpRate 53^x.s * llpRate 79^x.t)))

def mswBase (x : MttRow) (k : ℕ) : Prop :=
  x.k = k ∧ gerRep x.wd x.w (1/lrwW k) ∧
  glxVal k 11 x.p ∧ glxVal k 17 x.q ∧ glxVal k 19 x.r ∧
  glxVal k 53 x.s ∧ glxVal k 79 x.t ∧
  gerRep x.a x.ad (llbY k * mswDebit x)

instance mswBaseDec (x : MttRow) (k : ℕ) : Decidable (mswBase x k) := by
  unfold mswBase
  infer_instance

theorem msw_base (b : Bool) :
    ∀ z ∈ (mswRows b).zip (lotPaidOf b), mswBase z.1 z.2 := by
  cases b <;> decide +kernel

structure MswHead (x : MttRow) (k : ℕ) : Prop where
  key : x.k = k
  outside : gerRep x.wd x.w (1/lrwW k)
  p : x.p = (k+1).factorization 11
  q : x.q = (k+1).factorization 17
  r : x.r = (k+1).factorization 19
  s : x.s = (k+1).factorization 53
  t : x.t = (k+1).factorization 79
  a : gerRep x.a x.ad (llpCredit k)

theorem msw_head {x : MttRow} {k : ℕ} (test : mswBase x k) : MswHead x k := by
  obtain ⟨key, w, h11, h17, h19, h53, h79, a⟩ := test
  have p := glx_val (by decide) h11
  have q := glx_val (by decide) h17
  have r := glx_val (by decide) h19
  have s := glx_val (by decide) h53
  have t := glx_val (by decide) h79
  have same : mswDebit x = llpDebit k := by
    simp [mswDebit, llpDebit, crlLabels, p, q, r, s, t]
  rw [same] at a
  exact ⟨key, w, p, q, r, s, t, a⟩

#print axioms msw_base
#print axioms msw_head

end FiveSeedForest
