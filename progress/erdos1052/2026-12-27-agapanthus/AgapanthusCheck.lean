import AdonisHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {M H : ℕ} {xs ys : List ℕ}

def agpCheck (M : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | H, p::ps => decide (1<p ∧ p<H ∧ H%p=0 ∧ M%p=0) && agpCheck M (H-4) ps

theorem agp_append (first : agpCheck M H xs=true)
    (second : agpCheck M (H-4*xs.length) ys=true) :
    agpCheck M H (xs++ys)=true := by
  induction xs generalizing H with
  | nil => simpa using second
  | cons p ps ih =>
    rw [List.cons_append,agpCheck,Bool.and_eq_true]
    rw [agpCheck,Bool.and_eq_true] at first
    refine ⟨first.1,ih (H:=H-4) first.2 ?_⟩
    rw [List.length_cons,show H-4*(ps.length+1)=H-4-4*ps.length by omega] at second
    exact second

theorem agp_lift (j : ℕ) (check : agpCheck M H xs=true)
    (room : 4*xs.length≤H) : adoCheck 0 (H+M*j) xs=true := by
  induction xs generalizing H with
  | nil => rfl
  | cons p ps ih =>
    rw [agpCheck,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨lo,hi,dv,period⟩,rest⟩ := check
    rw [List.length_cons] at room
    rw [adoCheck,Bool.and_eq_true]
    constructor
    · have hit : p∣H+M*j := dvd_add (Nat.dvd_of_mod_eq_zero dv)
        (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero period) j)
      rw [adoReject,if_neg (by omega : p≠0),decide_eq_true_eq]
      exact ⟨lo,by omega,Nat.mod_eq_zero_of_dvd hit⟩
    rw [show H+M*j-4=H-4+M*j by omega]
    exact ih (H:=H-4) rest (by omega)

#print axioms agp_append
#print axioms agp_lift

end FiveSeedForest
