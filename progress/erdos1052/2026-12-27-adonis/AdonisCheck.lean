import AdonisReject

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {H k h p : ℕ} {xs ys : List ℕ}

def adoCheck (k : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | H, p::ps => adoReject k H p && adoCheck k (H-4) ps

theorem ado_append (first : adoCheck k H xs=true)
    (second : adoCheck k (H-4*xs.length) ys=true) :
    adoCheck k H (xs++ys)=true := by
  induction xs generalizing H with
  | nil => simpa using second
  | cons p ps ih =>
    rw [List.cons_append,adoCheck,Bool.and_eq_true]
    rw [adoCheck,Bool.and_eq_true] at first
    refine ⟨first.1,ih (H:=H-4) first.2 ?_⟩
    rw [List.length_cons,show H-4*(ps.length+1)=H-4-4*ps.length by omega] at second
    exact second

theorem ado_bound (check : adoCheck k H xs=true) (phase : H%4=1)
    (res : h%4=1) (hp : h.Prime) (le : h≤H) : h+4*xs.length≤H := by
  induction xs generalizing H with
  | nil => simpa using le
  | cons p ps ih =>
    rw [adoCheck,Bool.and_eq_true] at check
    have ne : h≠H := by
      intro eq
      exact ado_reject check.1 (eq ▸ hp)
    have next := ih (H:=H-4) check.2 (by omega) (by omega)
    rw [List.length_cons]
    omega

#print axioms ado_append
#print axioms ado_bound

end FiveSeedForest
