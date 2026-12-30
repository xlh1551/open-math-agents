import Ajuga53Odd

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

variable {n f L j h k x y p : ℕ} {S Y : Finset ℕ} {J : List ℕ}

theorem aju_cut (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : ord53State n S Y L j h k x y J) :
    ajuCut j h k x y = false := by
  obtain ⟨enough, three, all⟩ := aju_residue D large cost at60 state
  rw [ajuCut, ger_blt enough, decide_eq_false (not_not.mpr three), Bool.false_or, Bool.false_or]
  exact decide_eq_false fun ⟨eq,dv,bad⟩ => bad (all eq dv)

/-- Only proper divisors reject a candidate. The entries in the sieve
need no primality or completeness assumptions. -/
theorem aju_sieve (pr : p.Prime) : ajuSieve p = false := by
  cases hit : ajuSieve p with
  | false => rfl
  | true =>
    obtain ⟨d, _, check⟩ := List.any_eq_true.mp hit
    obtain ⟨mod, low, high⟩ := of_decide_eq_true check
    have := pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero mod)
    omega

/-- A genuine state always has a branch that escapes rejection. The
recursive call follows the least remaining prime, using its exact shift
cost and the available children guaranteed by the ordered transition. -/
theorem aju_node (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : ord53State n S Y L j h k x y J)
    (test : ajuNode f L j h k x y J = true) : False := by
  induction f generalizing Y L j h k x y J with
  | zero => exact Bool.false_ne_true test
  | succ f ih =>
    simp only [ajuNode, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at test
    obtain ⟨p, pm, least, low, high⟩ := aju_interval D large cost at60 state test.1
    obtain ⟨step, next⟩ := ord53_step D large cost at60 state pm least low high
    have lt := (Nat.lt_succ_of_le low).trans_le high
    have visit := test.2.resolve_left lt.not_ge
    have shape := (scl_equality D large cost).1
    have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
    have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
    have actual := oxs_complete D shape ha hb step visit
    obtain ⟨_, _, _, _, prime, res, _⟩ := step
    simp only [ajuChild, Nat.add_sub_cancel, res, bne_self_eq_false,
      aju_cut D large cost at60 next, aju_sieve prime, Bool.false_or] at actual
    exact ih next actual

/-- In the piece corresponding to the actual minimum, the first
callback must follow that prime and enter the ordinary recursion. -/
theorem aju_first (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : ord53State n S Y L j h k x y J)
    (pm : p ∈ kdnOutside n S false \ Y)
    (least : ∀ q ∈ kdnOutside n S false \ Y, p ≤ q)
    (test : ajuFirst (ajuSide p) f L j h k x y J = true) : False := by
  simp only [ajuFirst, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at test
  obtain ⟨q, qm, first, low, high⟩ := aju_interval D large cost at60 state test.1
  have eq := le_antisymm (least q qm) (first p pm)
  subst q
  obtain ⟨step, next⟩ := ord53_step D large cost at60 state pm least low high
  have lt := (Nat.lt_succ_of_le low).trans_le high
  have visit := test.2.resolve_left lt.not_ge
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have actual := oxs_complete D shape ha hb step visit
  obtain ⟨_, _, _, _, prime, res, _⟩ := step
  simp only [ajuChild, Nat.add_sub_cancel, res, bne_self_eq_false,
    aju_cut D large cost at60 next, aju_sieve prime, Bool.false_or] at actual
  exact aju_node D large cost at60 next actual

/-- The set remaining after the catalogue depends only on n and S.
Choose its least element before invoking the corresponding piece.
The reserve is k+1 and f further ordered steps follow the first. -/
theorem aju_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : ∀ p, zzpRoot (ajuReserve k f (ajuSide p)) (k+1) (2^24) = true) :
    (adoRoots n S).card ≤ k := by
  by_contra! many
  have far : k < ((kdnOutside n S false \ trfBase).filter fun q => 2^24 ≤ q).card := by
    apply many.trans_le
    apply card_le_card
    intro q qm
    obtain ⟨m, big⟩ := ado_root_mem D large cost at60 qm
    have miss : q ∉ trfBase := fun h =>
      (trf_size.2 q h).not_ge ((by decide : 2887 ≤ 2^24).trans big.le)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp m).1, miss⟩, big.le⟩
  have sub : adoRoots n S ⊆ adoRest n S := fun _ qm => (ado_root_mem D large cost at60 qm).1
  have pos : 0 < (adoRest n S).card :=
    (Nat.zero_le k).trans_lt (many.trans_le (card_le_card sub))
  obtain ⟨p, pm, least⟩ := (adoRest n S).exists_min_image id (card_pos.mp pos)
  have reached := zzp_reached D large cost at60 (by decide : 58000 ≤ 2^24) far (test p)
  obtain ⟨j,x,y,J,h,lo,hi,state,all⟩ :=
    ord53_initial D large cost at60 (show k+1 ≤ _ from many) reached
  have hit := List.all_eq_true.mp all (h-(k+1)) (List.mem_range.mpr (by omega))
  change (ajuCut j (k+1+(h-(k+1))) (k+1) x y ||
    ajuFirst (ajuSide p) f 58000 j (k+1+(h-(k+1))) (k+1) x y J) = true at hit
  rw [Nat.add_sub_of_le lo, aju_cut D large cost at60 state, Bool.false_or] at hit
  exact aju_first D large cost at60 state pm least hit

#print axioms aju_cut
#print axioms aju_sieve
#print axioms aju_node
#print axioms aju_first
#print axioms aju_bound

end FiveSeedForest
