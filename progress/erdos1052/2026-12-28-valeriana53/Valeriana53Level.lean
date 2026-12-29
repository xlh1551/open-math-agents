import Valeriana53Interval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n t u : ℕ} {S L K W H : Finset ℕ} {b : Bool}

theorem val_mono (sub : K ⊆ W) (L : Finset ℕ) : valOf L K ≤ valOf L W := by
  refine ⟨?_, inter_subset_inter sub (Subset.refl L)⟩
  intro s sm
  obtain ⟨mem, pos⟩ := mem_filter.mp sm
  exact mem_filter.mpr ⟨mem, pos.trans_le (ulm_mono sub L s)⟩

theorem val_cost (shape : S = crlLabels 53) (cap : valCap b L H)
    (ks : K ⊆ H) (ws : W ⊆ H) (same : valOf L K = valOf L W) :
    oddCost S K = oddCost S W := by
  have labels : valZ L K = valZ L W := congrArg Prod.fst same
  have keys : K ∩ L = W ∩ L := congrArg Prod.snd same
  unfold oddCost
  rw [shape]
  apply sum_congr rfl
  intro s sm
  rw [←ulm_rest L K s, ←ulm_rest L W s, val_unit cap ks s sm, val_unit cap ws s sm,
    labels, keys]

theorem val_strict (D : Data n S) (shape : S = crlLabels 53)
    (cap : valCap b (lotChosen n S) (anchorForest n S)) (ud : u ∣ padicValNat 2 n)
    (big : 3 ≤ t) (small : t < u) (div : t ∣ u) : valState n S t < valState n S u := by
  have seed := arn_restrict (arn_start D) ud
  have sub : arnForest n S t ⊆ arnForest n S u := arn_mono _ (arn_div seed.odd div)
  have inside := (tus_complete D shape ud).1
  refine lt_of_le_of_ne (val_mono sub _) ?_
  intro eq
  exact (arn_strict D seed big small div).ne (val_cost shape cap (sub.trans inside) inside eq)

/-- Any nontrivial restricted forest contains that of a prime divisor,
so it inherits a positive residual charge. -/
theorem val_positive (D : Data n S) (shape : S = crlLabels 53)
    (seven : ¬7 ∣ padicValNat 2 n) (td : t ∣ padicValNat 2 n) (ne : t ≠ 1) :
    (valZ (lotChosen n S) (arnForest n S t)).Nonempty := by
  obtain ⟨p, pr, div⟩ := Nat.exists_prime_and_dvd ne
  have big := (tul_divisor D seven (div.trans td) pr.ne_one).1
  obtain ⟨z, zm, pos⟩ := ulm_spare D shape pr (div.trans td) (by omega)
  have sub : arnForest n S p ⊆ arnForest n S t :=
    arn_mono _ (arn_div (arn_restrict (arn_start D) td).odd div)
  exact ⟨z, mem_filter.mpr ⟨zm, pos.trans_le (ulm_mono sub _ z)⟩⟩

theorem val_level (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (vector : chvVector (sourceForest n S 2) 53 = tmxH50.1)
    (seven : ¬7 ∣ padicValNat 2 n) (sel : lotChosen n S = tulKeys b)
    (td : t ∣ padicValNat 2 n) (ne : t ≠ 1) : valReady b (valState n S t) := by
  let K := arnForest n S t
  let H := anchorForest n S
  let L := lotChosen n S
  let X := K ∩ L
  have cap : valCap b L H := ulm_cap b vector sel
  obtain ⟨sub, _, _, first, second, _, _, rs, bal⟩ := tus_complete D shape td
  have xa : X ⊆ L := inter_subset_right
  have key : X ⊆ tulKeys b := xa.trans sel.le
  refine ⟨val_positive D shape seven td ne, val_sub cap sub, key, ?_⟩
  change valNear b (valBase (valZ L K) * ∏ q ∈ K ∩ L, vacCoeff q)
  rw [val_weight shape cap sub]
  have low : fmtRatio tmxH50.1 ≤ arnRatio H := by
    rw [←vector, (mlw_index D shape).2.2]
    exact (eut_binary D large).1
  have high : arnRatio H ≤ fmtRatio tmxH50.1 * (1+1/2^30) := by
    rw [←vector, (mlw_index D shape).2.2]
    exact (eut_binary D large).2
  have bn : 0 ≤ fmtRatio tmxH50.1 * (1+1/2^30) :=
    (by norm_num : (0:ℚ) ≤ 2/3).trans (urt_global.1.le.trans (low.trans high))
  have left := val_price cap sub first
  have right := val_price cap (show H \ K ⊆ H from sdiff_subset)
    (by rw [tus_residual]; exact second)
  rw [tus_residual] at right
  obtain ⟨km, vp⟩ := urt_ratios sub (urt_global.1.trans_le low)
  have prod : urtP (L \ X) * urtP X = urtP L := prod_sdiff (f := llbY) xa
  have coeff := val_endpoint b
  rw [←sel, ←prod] at coeff
  have lower := val_lower (val_rate _) (val_rate _) vp (val_nonneg key)
    (rs.le.trans high) bn (val_debit cap sub) coeff right
  exact val_near (tul_divisor D seven td ne).1 (by positivity : (0:ℚ) ≤ 3 * aubOdd S K)
    (val_rate _) (urt_mass D km) bal left lower

#print axioms val_mono
#print axioms val_cost
#print axioms val_strict
#print axioms val_positive
#print axioms val_level

end FiveSeedForest
