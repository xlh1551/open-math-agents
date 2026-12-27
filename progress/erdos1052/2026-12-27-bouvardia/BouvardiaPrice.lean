import BouvardiaNear

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b F q r z : ℕ} {S T : Finset ℕ}

theorem bov_price (D : Data n S) (cheap : oddCost S T=1) :
    ∃ z∈S, ∃ r∈T,z∣r+1 ∧ ascPay S T=2^(charge T 2)*z := by
  have ex : ∃ z∈S, ∃ r∈T,z∣r+1 := by
    by_contra! bad
    have zero : oddCost S T=0 := by
      apply sum_eq_zero
      intro s sm
      apply Nat.factorization_eq_zero_of_not_dvd
      intro dv
      have sp := ((D.repeated s).mp sm).1
      obtain ⟨r,rm,rd⟩ := sp.prime.exists_mem_finset_dvd
        (show s∣∏ i∈T,(i+1) from dv)
      exact bad s sm r rm rd
    omega
  obtain ⟨z,zm,r,rm,dv⟩ := ex
  have zp := ((D.repeated z).mp zm).1
  have no2 : 2∉S := fun m => ((D.repeated 2).mp m).2.1 rfl
  have pos : 0<charge T z :=
    zp.factorization_pos_of_dvd (show shiftProduct T≠0 from
      (prod_pos (fun q (_ : q∈T) => Nat.succ_pos q)).ne')
      (dv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) rm))
  have total : (∑s∈S.erase z,charge T s)+charge T z=1 :=
    (sum_erase_add _ _ zm).trans cheap
  refine ⟨z,zm,r,rm,dv,?_⟩
  unfold ascPay
  rw [prod_insert no2,prod_eq_single_of_mem z zm,show charge T z=1 by omega,pow_one]
  intro s sm ne
  have upper : charge T s≤∑u∈S.erase z,charge T u :=
    single_le_sum (f:=charge T) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,sm⟩)
  rw [show charge T s=0 by omega,pow_zero]

theorem bov_ratio (D : Data n S) (pos : 0<F) (clean : ∀ s∈insert 2 S,¬s∣F)
    (cap : F*shiftProduct (forest (ordinary n S) F)∣2*n)
    (price : ascPay S (forest (ordinary n S) F)=
      2^(charge (forest (ordinary n S) F) 2)*z) (zp : 0<z) :
    let W := forest (ordinary n S) F
    arnRatio W=(F:ℚ)/(2^(charge W 2)*z) := by
  intro W
  have balance : F*shiftProduct W=ascPay S W*(∏ q∈W,q) := arn_balance D pos clean cap
  rw [price] at balance
  have cast : (F:ℚ)*(∏ q∈W,((q:ℚ)+1)) = 2^(charge W 2)*z*∏ q∈W,(q:ℚ) := by
    change F*(∏ q∈W,(q+1)) = 2^(charge W 2)*z*∏ q∈W,q at balance
    have lifted := congrArg (Nat.cast : ℕ→ℚ) balance
    push_cast at lifted
    exact lifted
  unfold arnRatio
  rw [prod_div_distrib]
  apply (div_eq_div_iff (show (∏ q∈W,((q:ℚ)+1))≠0 from
    (prod_pos (fun _ _ => by positivity)).ne') (by positivity)).mpr
  rw [mul_comm]
  exact cast.symm

theorem bov_other (D : Data n S) (cheap : oddCost S T=1)
    (rm : r∈T) (zm : z∈S) (dv : z∣r+1) (qm : q∈T) (ne : q≠r) : ¬z∣q+1 := by
  intro h
  have one := arc_paid D zm dv
  have two := arc_paid D zm h
  have sub : ({q,r} : Finset ℕ)⊆T := insert_subset qm (singleton_subset_iff.mpr rm)
  have cut := arn_cost_mono S sub
  rw [cost_by_vertex S ({q,r} : Finset ℕ),
    sum_insert (show q∉({r} : Finset ℕ) by simpa using ne),sum_singleton] at cut
  omega

#print axioms bov_price
#print axioms bov_ratio
#print axioms bov_other

end FiveSeedForest
