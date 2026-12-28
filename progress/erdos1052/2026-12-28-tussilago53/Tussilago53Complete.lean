import Tussilago53Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n t : ℕ} {S W H : Finset ℕ}

theorem tus_charge (sub : W ⊆ H) (s : ℕ) :
    charge (H \ W) s + charge W s = charge H s := by
  rw [ffw_charge, ffw_charge, ffw_charge, sum_sdiff sub]

theorem tus_odd (S : Finset ℕ) (sub : W ⊆ H) :
    aubOdd S (H \ W) * aubOdd S W = aubOdd S H := by
  unfold aubOdd
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro s _
  rw [←pow_add, tus_charge sub]

theorem tus_ratio (sub : W ⊆ H) :
    arnRatio (H \ W) * arnRatio W = arnRatio H :=
  prod_sdiff (f := fun q : ℕ => (q : ℚ)/(q+1)) sub

/-- Keep the full odd support product in the balance of the restricted
seed, without assuming that every support charge vanishes. -/
theorem tus_balance (D : Data n S) (seed : ArnSeed n S t) :
    let K := arnForest n S t
    (3:ℚ) * aubOdd S K * arnRatio K * 2^charge K 2 = 2^t+1 := by
  intro K
  have pos := Nat.pos_of_dvd_of_pos (arn_factor seed.odd) (Nat.succ_pos _)
  have no : 2 ∉ S := fun h => ((D.repeated 2).mp h).2.1 rfl
  have eq : arnU t * shiftProduct K =
      (∏ s ∈ insert 2 S, s^charge K s) * ∏ q ∈ K, q :=
    arn_balance D pos (arn_clean seed) seed.cap
  rw [prod_insert no] at eq
  change arnU t * (∏ q ∈ K, (q+1)) = (2^charge K 2 * aubOdd S K) * ∏ q ∈ K, q at eq
  have cast := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at cast
  have price : ((2:ℚ)^charge K 2 * aubOdd S K) * arnRatio K = arnU t := by
    unfold arnRatio
    rw [prod_div_distrib, ←mul_div_assoc]
    apply (div_eq_iff (show (∏ q ∈ K, ((q:ℚ)+1)) ≠ 0 from
      (prod_pos fun _ _ => by positivity).ne')).mpr
    exact cast.symm
  have identity : (2:ℚ)^t+1 = 3 * (arnU t : ℚ) := by exact_mod_cast arn_identity seed.odd
  rw [identity, ←price]
  ring

/-- Each prime index at least thirteen supplies a support label
from within its own restricted forest, outside the selected keys. -/
theorem tus_supplier (D : Data n S) (tp : t.Prime) (td : t ∣ padicValNat 2 n)
    (big : 13 ≤ t) :
    ∃ r ∈ arnForest n S t, r ∉ lotKeys ∧ r % 8 = 3 ∧
      ∃ z ∈ S, z % 3 = 2 ∧ z ∣ r+1 := by
  have seed := arn_restrict (arn_start D) td
  have eq := arn_identity seed.odd
  obtain ⟨r, pr, dv, rem, z, sm, res, hit⟩ := aph_paid D seed.base big seed.odd eq
  obtain ⟨inside, ord, small⟩ := aph_factor D seed.base tp seed.odd eq pr dv
  have ro := (mem_filter.mp inside).1
  have rm : r ∈ arnForest n S t := mem_filter.mpr ⟨ro, r, ro, dv, Relation.ReflTransGen.refl⟩
  have power := dv.trans (arn_factor seed.odd)
  exact ⟨r, rm, teu_absent pr big (index_one_mod_six D tp td) small ord rem power,
    rem, z, sm, res, hit⟩

theorem tus_spare (D : Data n S) (tp : t.Prime) (td : t ∣ padicValNat 2 n)
    (big : 13 ≤ t) :
    let K := arnForest n S t
    ∃ z ∈ S, z % 3 = 2 ∧ charge (K ∩ lotChosen n S) z < charge K z := by
  intro K
  let X := K ∩ lotChosen n S
  obtain ⟨r, rm, away, _, z, sm, res, hit⟩ := tus_supplier D tp td big
  have miss : r ∉ X := fun m => away (mem_inter.mp (mem_inter.mp m).2).2
  have extra : z ∣ shiftProduct (K \ X) :=
    hit.trans (dvd_prod_of_mem (fun q : ℕ => q+1)
      (show r ∈ K \ X from mem_sdiff.mpr ⟨rm, miss⟩))
  have pos : 0 < shiftProduct (K \ X) := prod_pos (fun _ _ => Nat.succ_pos _)
  have lower : 0 < charge (K \ X) z :=
    ((D.repeated z).mp sm).1.factorization_pos_of_dvd pos.ne' extra
  have sub : X ⊆ K := inter_subset_left
  have sum := tus_charge sub z
  refine ⟨z, sm, res, ?_⟩
  change charge X z < charge K z
  omega

/-- The two closed sets, prices, exact products and restricted
seed balance for any divisor of the original dyadic exponent. -/
theorem tus_complete (D : Data n S) (shape : S = crlLabels 53) (td : t ∣ padicValNat 2 n) :
    let K := arnForest n S t
    let T := anchorForest n S
    let V := T \ K
    let X := K ∩ lotChosen n S
    K ⊆ T ∧ chrClosed n S K ∧ chrClosed n S V ∧
    tusBound K X ∧ tusBound V (lotChosen n S \ X) ∧
    (∀ s : ℕ, charge V s + charge K s = charge T s) ∧
    aubOdd S V * aubOdd S K = aubOdd S T ∧ arnRatio V * arnRatio K = arnRatio T ∧
    (3:ℚ) * aubOdd S K * arnRatio K * 2^charge K 2 = 2^t+1 := by
  intro K T V X
  have start := arn_start D
  have seed := arn_restrict start td
  have div := (arn_factor seed.odd).trans (aty_lift start.odd td)
  have clean := (arn_squarefree D seed).2
  obtain ⟨sub, left, right⟩ := tus_closed D div clean
  obtain ⟨first, second⟩ := tus_prices D shape div clean
  exact ⟨sub, left, right, first, second, tus_charge sub,
    tus_odd S sub, tus_ratio sub, tus_balance D seed⟩

#print axioms tus_charge
#print axioms tus_odd
#print axioms tus_ratio
#print axioms tus_balance
#print axioms tus_supplier
#print axioms tus_spare
#print axioms tus_complete

end FiveSeedForest
