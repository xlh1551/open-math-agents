import AsclepiasReject

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q r : ℕ} {S : Finset ℕ}

theorem asc_decreasing (ed : edge (ordinary n S) q r) : r<q := by
  obtain ⟨qn,q2,_⟩ := mem_filter.mp ed.1
  obtain ⟨rn,r2,_⟩ := mem_filter.mp ed.2.1
  exact asc_step (Nat.prime_of_mem_primeFactors qn) q2
    (Nat.prime_of_mem_primeFactors rn) r2 ed.2.2

theorem asc_path (path : Relation.ReflTransGen (edge (ordinary n S)) q r) : r≤q := by
  induction path with
  | refl => exact le_rfl
  | tail _ step ih => exact (asc_decreasing step).le.trans ih

theorem asc_pool_data (D : Data n S) (seed : ArnSeed n S p) :
    arnForest n S p⊆ascPool S p := by
  have pos := Nat.pos_of_dvd_of_pos (arn_factor seed.odd) (Nat.succ_pos _)
  intro r rm
  have ne : r≠3 := fun h => arn_no_three D (arn_squarefree D seed).2 (h ▸ rm)
  obtain ⟨ro,q,_,qd,path⟩ := mem_filter.mp rm
  have res := ordinary_mod_three D ro ne
  obtain ⟨rn,r2,rs⟩ := mem_filter.mp ro
  have rp := Nat.prime_of_mem_primeFactors rn
  have two := rp.two_le
  have odd := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  exact asc_pool.mpr ⟨⟨by omega,(asc_path path).trans (Nat.le_of_dvd pos qd)⟩,rp,res,rs⟩

theorem asc_root_data (D : Data n S) (seed : ArnSeed n S p) (rp : r.Prime)
    (hit : r∣arnU p) : r∈arnForest n S p := by
  have ro := aph_ordinary D (by have := Nat.odd_iff.mp seed.odd;omega)
    seed.base.dvd seed.base.clean rp (hit.trans (arn_factor seed.odd))
  exact mem_filter.mpr ⟨ro,r,ro,hit,Relation.ReflTransGen.refl⟩

theorem asc_pay_data (D : Data n S) (seed : ArnSeed n S p) :
    let T := arnForest n S p
    arnU p*shiftProduct T=ascPay S T*(∏ r∈T,r) := by
  have pos := Nat.pos_of_dvd_of_pos (arn_factor seed.odd) (Nat.succ_pos _)
  exact arn_balance D pos (arn_clean seed) seed.cap

#print axioms asc_decreasing
#print axioms asc_path
#print axioms asc_pool_data
#print axioms asc_root_data
#print axioms asc_pay_data

end FiveSeedForest
