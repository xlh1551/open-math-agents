import GypsophilaInputs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Reject the vector immediately if its ratio or any uniform cut excludes
it. Otherwise reject every free subset by the paid-key search. -/
def gypStart (p q r s t : ℕ) : Bool :=
  let v : ChvVector := (p,q,r,s,t)
  let m := fmtBits v
  let h := 2*2^m
  let k := 3*chvProduct 53 v
  Bool.not (h.blt k) || (
  let a := 160000^m
  let b := 160001^m
  let den := gypDen p q r s t
  let mu0 := gypNum .primary p q r s t
  let mu1 := gypNum .secondary p q r s t
  let mu2 := gypNum .tertiary p q r s t
  gypCuts m mu0 den s t ||
  gldFlags.all (fun g => gerRun glxRows (g.o*h*a) (g.od*k*b)
    (g.b0*k*den) (g.d0*h*mu0) (g.b1*k*den) (g.d1*h*mu1)
    (g.b2*k*den) (g.d2*h*mu2) p q r s t))

theorem gyp_start {p q r s t : ℕ} {G : Finset ℕ}
    (test : gypStart p q r s t = true) : ¬gznRoot (p,q,r,s,t) G := by
  intro ok
  have hit : (2*2^fmtBits (p,q,r,s,t) : ℕ).blt (3*chvProduct 53 (p,q,r,s,t)) = true := by
    rw [Nat.blt_eq]
    exact ok.2.1
  simp only [gypStart, hit, Bool.not_true, Bool.false_or, gyp_checks p q r s t ok] at test
  obtain ⟨g, mem, flag⟩ := gld_pick ok.2.2.1
  exact ger_reject glx_complete.1 (gyp_inputs p q r s t flag)
    (List.all_eq_true.mp test g mem) ok

def gypTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | i+1 => f (i+1) && gypTo f i

theorem gyp_to {f : ℕ → Bool} {i n : ℕ} (ok : gypTo f n = true) (le : i ≤ n) :
    f i = true := by
  induction n with
  | zero =>
    rw [Nat.eq_zero_of_le_zero le]
    exact ok
  | succ n ih =>
    rw [gypTo, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · rw [eq]
      exact ok.1
    exact ih ok.2 (Nat.le_of_lt_succ lt)

/-- One closed interval of the second coordinate, with the first fixed. -/
def gypBatch (p lo hi : ℕ) : Bool :=
  gypTo (fun j =>
    let q := j+lo
    gypTo (fun r =>
      gypTo (fun s =>
        gypTo (fun t => gypStart p q r s t) (22-p-q-r-s)) (22-p-q-r)) (22-p-q)) (hi-lo)

theorem gyp_batch {p lo hi q r s t : ℕ} (ok : gypBatch p lo hi = true)
    (left : lo ≤ q) (right : q ≤ hi) (cost : fmtTotal (p,q,r,s,t) ≤ 22) :
    gypStart p q r s t = true := by
  simp only [fmtTotal] at cost
  unfold gypBatch at ok
  have qok := gyp_to ok (show q-lo ≤ hi-lo by omega)
  dsimp only at qok
  rw [Nat.sub_add_cancel left] at qok
  have rok := gyp_to qok (show r ≤ 22-p-q by omega)
  have sok := gyp_to rok (show s ≤ 22-p-q-r by omega)
  exact gyp_to sok (show t ≤ 22-p-q-r-s by omega)

#print axioms gyp_start
#print axioms gyp_to
#print axioms gyp_batch

end FiveSeedForest
