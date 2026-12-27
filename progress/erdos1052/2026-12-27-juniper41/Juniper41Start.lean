import Juniper41Inputs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Reject the vector immediately if its ratio or any uniform cut excludes
it. Otherwise reject every free subset by the paid-key search. -/
def jnpStart (p q r s t : ℕ) : Bool :=
  let v : ChvVector := (p,q,r,s,t)
  let m := ibsBits v
  let h := 2*2^m
  let k := 3*chvProduct 41 v
  Bool.not (h.blt k) || (
  let a := 36000^m
  let b := 36001^m
  let den := jnpDen p q r s t
  let mu0 := jnpNum p q r s t
  jnpCuts m mu0 den s t ||
  jctFlags.all (fun g => jbrRun jrcRows (g.o*h*a) (g.od*k*b)
    (g.b0*k*den) (g.d0*h*mu0) p q r s t))

theorem jnp_start {p q r s t : ℕ} {G : Finset ℕ}
    (test : jnpStart p q r s t = true) : ¬ixbRoot (p,q,r,s,t) G := by
  intro ok
  have hit : (2*2^ibsBits (p,q,r,s,t) : ℕ).blt (3*chvProduct 41 (p,q,r,s,t)) = true := by
    rw [Nat.blt_eq]
    exact ok.2.1
  simp only [jnpStart, hit, Bool.not_true, Bool.false_or, jnp_checks p q r s t ok] at test
  obtain ⟨g, mem, flag⟩ := jct_pick ok.2.2.1
  exact jbr_reject jrc_complete.1 (jnp_inputs p q r s t flag)
    (List.all_eq_true.mp test g mem) ok

def jnpTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | i+1 => f (i+1) && jnpTo f i

theorem jnp_to {f : ℕ → Bool} {i n : ℕ} (ok : jnpTo f n = true) (le : i ≤ n) :
    f i = true := by
  induction n with
  | zero =>
    rw [Nat.eq_zero_of_le_zero le]
    exact ok
  | succ n ih =>
    rw [jnpTo, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · rw [eq]
      exact ok.1
    exact ih ok.2 (Nat.le_of_lt_succ lt)

/-- One closed interval of the second coordinate, with the first fixed. -/
def jnpBatch (p lo hi : ℕ) : Bool :=
  jnpTo (fun j =>
    let q := j+lo
    jnpTo (fun r =>
      jnpTo (fun s =>
        jnpTo (fun t => jnpStart p q r s t) (13-p-q-r-s)) (13-p-q-r)) (13-p-q)) (hi-lo)

theorem jnp_batch {p lo hi q r s t : ℕ} (ok : jnpBatch p lo hi = true)
    (left : lo ≤ q) (right : q ≤ hi) (cost : ibsTotal (p,q,r,s,t) ≤ 13) :
    jnpStart p q r s t = true := by
  simp only [ibsTotal] at cost
  unfold jnpBatch at ok
  have qok := jnp_to ok (show q-lo ≤ hi-lo by omega)
  dsimp only at qok
  rw [Nat.sub_add_cancel left] at qok
  have rok := jnp_to qok (show r ≤ 13-p-q by omega)
  have sok := jnp_to rok (show s ≤ 13-p-q-r by omega)
  exact jnp_to sok (show t ≤ 13-p-q-r-s by omega)

#print axioms jnp_start
#print axioms jnp_to
#print axioms jnp_batch

end FiveSeedForest
