import CelosiaEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r : ℕ} {S W : Finset ℕ}

def cedY (q : ℕ) : ℚ := ((q:ℚ)-cedC q)/(q+1)
def cedBoost (q : ℕ) : ℚ := (q:ℚ)/(q-cedC q)

theorem ced_nonneg (h : 1 < q) : 0 ≤ cedY q := by
  have gt : (1:ℚ) < q := by exact_mod_cast h
  exact div_nonneg (sub_nonneg.mpr ((ced_unit q).2.trans gt.le)) (by positivity)

theorem ced_one (q : ℕ) : cedY q ≤ 1 :=
  (div_le_one (by positivity : (0:ℚ) < q+1)).mpr (by linarith [(ced_unit q).1])

theorem ced_boost (h : 1 < q) : 1 ≤ cedBoost q := by
  have gt : (1:ℚ) < q := by exact_mod_cast h
  have pos : 0 < (q:ℚ)-cedC q := sub_pos.mpr ((ced_unit q).2.trans_lt gt)
  exact (one_le_div pos).mpr (sub_le_self _ (ced_unit q).1)

theorem ced_step (rp : r.Prime) (qp : q.Prime)
    (rm : r%6 = 1) (qm : q%6 = 1) (dv : q ∣ r+1) :
    1 ≤ cedY r * cedBoost q := by
  have gt : (1:ℚ) < q := by exact_mod_cast qp.one_lt
  have pos : 0 < (q:ℚ)-cedC q := sub_pos.mpr ((ced_unit q).2.trans_lt gt)
  unfold cedY cedBoost
  rw [div_mul_div_comm, one_le_div (mul_pos (by positivity) pos)]
  linarith only [ced_edge rp rm qm dv]

theorem ced_spec (D : Data n S) (h : q ∈ (ordinary n S).erase 3) :
    q.Prime ∧ q%6 = 1 := by
  obtain ⟨ne, mem⟩ := mem_erase.mp h
  obtain ⟨pm, q2, out⟩ := mem_filter.mp mem
  have pr := Nat.prime_of_mem_primeFactors pm
  have one := simple D pr q2 (Nat.dvd_of_mem_primeFactors pm) out
  have res := D.simpleResidue q pm q2 one
  have miss : ¬3 ∣ q := fun d => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d).symm
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two q2)
  exact ⟨pr, by omega⟩

-- Combine the child selection of ArnicaLeaves with the multiplicative
-- pairing in AubrietaWeight. No restriction on the source or odd cost.
theorem ced_weight (D : Data n S) (sub : W ⊆ (ordinary n S).erase 3) :
    (∏ r ∈ arn_terminals W, cedY r) ≤ arnRatio W := by
  have pr (r : ℕ) (h : r ∈ W) : r.Prime := (ced_spec D (sub h)).1
  have res (r : ℕ) (h : r ∈ W) : r%6 = 1 := (ced_spec D (sub h)).2
  let L := arn_terminals W
  let U := W \ L
  have leaves : L⊆W := filter_subset _ _
  have inside : U⊆W := sdiff_subset
  have existsChild : ∀ r∈U,∃ q∈W,q∣r+1 := by
    intro r rm
    obtain ⟨rt,abs⟩ := mem_sdiff.mp rm
    by_contra! no
    exact abs (mem_filter.mpr ⟨rt,no⟩)
  let child (r : ℕ) := if h : r∈U then (existsChild r h).choose else 0
  have spec (r : ℕ) (h : r∈U) : child r∈W ∧ child r∣r+1 := by
    simpa only [child,dif_pos h] using (existsChild r h).choose_spec
  have inj : Set.InjOn child ↑U := by
    intro r rm s sm eq
    have a := spec r rm
    have b := spec s sm
    rw [←eq] at b
    by_contra ne
    obtain ⟨qm, q2, qs⟩ := mem_filter.mp (mem_of_mem_erase (sub a.1))
    have rr := mem_of_mem_erase (sub (inside rm))
    have ss := mem_of_mem_erase (sub (inside sm))
    exact separated D (mem_filter.mp rr).1 (mem_filter.mp ss).1 ne
      (Nat.prime_of_mem_primeFactors qm) q2 qs (arn_shifted_dvd D rr a.2) (arn_shifted_dvd D ss b.2)
  have cover : U.image child⊆W := by
    intro q qm
    obtain ⟨r,rm,rfl⟩ := mem_image.mp qm
    exact (spec r rm).1
  have boost : (∏ r∈U,cedBoost (child r))≤∏ q∈W,cedBoost q := by
    rw [←prod_image inj]
    exact prod_le_prod_of_subset_of_one_le cover
      (fun _ h => zero_le_one.trans (ced_boost (pr _ (cover h)).one_lt))
      (fun _ h _ => ced_boost (pr _ h).one_lt)
  have pair : 1≤(∏ r∈U,cedY r)*(∏ q∈W,cedBoost q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left boost
      (prod_nonneg (fun _ h => ced_nonneg (pr _ (inside h)).one_lt)))
    rw [←prod_mul_distrib]
    exact one_le_prod (fun _ h =>
      ced_step (pr _ (inside h)) (pr _ (spec _ h).1) (res _ (inside h)) (res _ (spec _ h).1) (spec _ h).2)
  have split : (∏ r∈U,cedY r)*(∏ r∈L,cedY r)=∏ r∈W,cedY r := prod_sdiff leaves
  calc
    (∏ r∈L,cedY r) ≤ ((∏ r∈U,cedY r)*(∏ q∈W,cedBoost q))*(∏ r∈L,cedY r) :=
      le_mul_of_one_le_left (prod_nonneg fun _ h => ced_nonneg (pr _ (leaves h)).one_lt) pair
    _ = (∏ r∈W,cedY r)*(∏ q∈W,cedBoost q) := by rw [mul_right_comm,split]
    _ = arnRatio W := by
      rw [←prod_mul_distrib]
      apply prod_congr rfl
      intro r rm
      have gt : (1:ℚ)<r := by exact_mod_cast (pr _ rm).one_lt
      have pos : 0 < (r:ℚ)-cedC r := sub_pos.mpr ((ced_unit r).2.trans_lt gt)
      unfold cedY cedBoost
      rw [div_mul_div_comm, mul_comm ((r:ℚ)-cedC r), mul_div_mul_right _ _ pos.ne']

#print axioms ced_nonneg
#print axioms ced_one
#print axioms ced_boost
#print axioms ced_step
#print axioms ced_spec
#print axioms ced_weight

end FiveSeedForest
