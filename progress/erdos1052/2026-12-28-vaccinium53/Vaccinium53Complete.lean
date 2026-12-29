import Vaccinium53Sound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {X Y : Finset ℕ} {n t u : ℕ} {S : Finset ℕ}

theorem vac_join {a b : ℕ} (r : VacRow) (rs : List VacRow)
    (skip : vacScan rs a b = true) (take : vacScan rs (a*r.2.1) (b*r.2.2) = true) :
    vacScan (r :: rs) a b = true := by
  change (vacScan rs a b && vacScan rs (a*r.2.1) (b*r.2.2)) = true
  rw [Bool.and_eq_true]
  exact ⟨skip, take⟩

theorem vac_cover :
    tlxU.toFinset ⊆ insert 31 (insert 37 (vacRows.map Prod.fst).toFinset) := by
  decide +kernel

theorem vac_tail : ∀ r ∈ vacRows, 0 < r.2.2 ∧ vacCoeff r.1 = (r.2.1 : ℚ) / r.2.2 :=
  fun r rm => vac_rows r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rm))

/-- For a spare 17 the two pivots cannot both be absent. -/
theorem vac_seventeen (sub : X ⊆ tlxU.toFinset) (near : urtNear (urtWeight 17 X)) :
    31 ∈ X ∨ 37 ∈ X := by
  by_contra! miss
  have cut : X ⊆ (vacRows.map Prod.fst).toFinset := by
    intro q qm
    have ban31 : q ≠ 31 := fun eq => miss.1 (eq ▸ qm)
    have ban37 : q ≠ 37 := fun eq => miss.2 (eq ▸ qm)
    exact (mem_insert.mp ((mem_insert.mp (vac_cover (sub qm))).resolve_left ban31)).resolve_left ban37
  rw [vac_weight, Nat.cast_ofNat, vac_base.1] at near
  exact vac_scan vacRows vac_tail (by decide : 0 < 2353) cut vac_bare near

/-- For a spare 53 both pivots must be present. The scan with neither
pivot is shared by the two tests. -/
theorem vac_fiftythree (sub : X ⊆ tlxU.toFinset) (near : urtNear (urtWeight 53 X)) :
    31 ∈ X ∧ 37 ∈ X := by
  rw [vac_weight, Nat.cast_ofNat, vac_base.2] at near
  have full := sub.trans vac_cover
  constructor
  · by_contra miss
    have cut : X ⊆ ((vac37 :: vacRows).map Prod.fst).toFinset := by
      simp only [List.map_cons, List.toFinset_cons]
      intro q qm
      exact (mem_insert.mp (full qm)).resolve_left (fun eq => miss (eq ▸ qm))
    have test : vacScan (vac37 :: vacRows) 159000000 1000003 = true :=
      vac_join vac37 vacRows vac_bareb vac_second
    exact vac_scan _ (fun r rm => vac_rows r (List.mem_cons_of_mem _ rm))
      (by decide : 0 < 1000003) cut test near
  by_contra miss
  have cut : X ⊆ ((vac31 :: vacRows).map Prod.fst).toFinset := by
    simp only [List.map_cons, List.toFinset_cons]
    intro q qm
    rcases mem_insert.mp (full qm) with eq | rem
    · exact mem_insert.mpr (Or.inl eq)
    exact mem_insert_of_mem ((mem_insert.mp rem).resolve_left (fun eq => miss (eq ▸ qm)))
  have valid : ∀ r ∈ vac31 :: vacRows, 0 < r.2.2 ∧ vacCoeff r.1 = (r.2.1 : ℚ) / r.2.2 := by
    intro r rm
    rcases List.mem_cons.mp rm with rfl | rem
    · exact vac_rows _ (List.mem_cons_self ..)
    exact vac_tail _ rem
  have test : vacScan (vac31 :: vacRows) 159000000 1000003 = true :=
    vac_join vac31 vacRows vac_bareb vac_first
  exact vac_scan _ valid (by decide : 0 < 1000003) cut test near

theorem vac_clash (dis : Disjoint X Y)
    (left : urtNear (urtWeight 17 (X ∩ tlxU.toFinset)))
    (right : urtNear (urtWeight 53 (Y ∩ tlxU.toFinset))) : False := by
  obtain ⟨a, b⟩ := vac_fiftythree inter_subset_right right
  rcases vac_seventeen inter_subset_right left with h|h
  · exact disjoint_left.mp dis (mem_inter.mp h).1 (mem_inter.mp a).1
  exact disjoint_left.mp dis (mem_inter.mp h).1 (mem_inter.mp b).1

theorem vac_unique (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (tp : t.Prime) (up : u.Prime) (td : t ∣ padicValNat 2 n)
    (ud : u ∣ padicValNat 2 n) : t = u := by
  by_contra ne
  have dis := tus_prime_disjoint D tp up td ud ne
  have seven := tul_seven D large cost at60
  have lt := (tul_divisor D seven td tp.ne_one).1
  have lu := (tul_divisor D seven ud up.ne_one).1
  obtain ⟨sel, split⟩ := ulm_complete D large cost at60 tp up td ud ne
  rcases split with ⟨x, y⟩ | ⟨x, y⟩
  · exact vac_clash dis
      (urt_complete D large cost at60 td lt sel (Or.inl ⟨rfl, rfl⟩) x).2
      (urt_complete D large cost at60 ud lu sel (Or.inr ⟨rfl, rfl⟩) y).2
  exact vac_clash dis.symm
    (urt_complete D large cost at60 ud lu sel (Or.inl ⟨rfl, rfl⟩) y).2
    (urt_complete D large cost at60 td lt sel (Or.inr ⟨rfl, rfl⟩) x).2

/-- At index sixty and binary odd cost thirteen, the binary exponent
has exactly one prime divisor. The exponent of this prime may be one. -/
theorem vac_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    IsPrimePow (padicValNat 2 n) ∧
    ∃ p k : ℕ, p.Prime ∧ 31 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ p^k = padicValNat 2 n := by
  have power : IsPrimePow (padicValNat 2 n) := by
    obtain ⟨p, pr, dv⟩ := Nat.exists_prime_and_dvd (show padicValNat 2 n ≠ 1 by omega)
    exact isPrimePow_iff_unique_prime_dvd.mpr
      ⟨p, ⟨pr, dv⟩, fun _ h => vac_unique D large cost at60 h.1 pr h.2 dv⟩
  obtain ⟨p, k, pr, pos, eq⟩ := (isPrimePow_nat_iff _).mp power
  have dv : p ∣ padicValNat 2 n := eq ▸ dvd_pow_self p pos.ne'
  obtain ⟨low, res⟩ := tul_divisor D (tul_seven D large cost at60) dv pr.ne_one
  exact ⟨power, p, k, pr, low, res, pos, eq⟩

theorem vac_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (many : ¬IsPrimePow (padicValNat 2 n)) :
    61 ≤ kdnM n S := by
  have lower := thl_complete D large cost
  by_contra! upper
  exact many (vac_complete D large cost (by omega)).1

#print axioms vac_join
#print axioms vac_cover
#print axioms vac_tail
#print axioms vac_seventeen
#print axioms vac_fiftythree
#print axioms vac_clash
#print axioms vac_unique
#print axioms vac_complete
#print axioms vac_raise

end FiveSeedForest
