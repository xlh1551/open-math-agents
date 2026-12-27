import ArctotisSingle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

-- The first index alone gives a positively charged root. Its children
-- count separately from the roots even when the descent has many steps.
theorem arc_paid_root (D : Data n S) (large : 17≤padicValNat 2 n) :
    let W := anchorForest n S
    ∃ r∈basinRoots W,0<oddCost S {r} ∧
      2≤(basinRoots W).card+(ordinaryChildren W r).card := by
  intro W
  obtain ⟨t,dv,tp,big,res⟩ := aph_start D large
  have oe : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := D.residue;omega)
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have seed := aph_restrict (aph_initial D) oe dv
  have hit : 3∣2^t+1 := by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨Q,eq⟩ := hit
  have root : ∀ a : ℕ,a.Prime → a∣Q → a∈basinRoots W := by
    intro a ap cut
    have := (aph_factor D seed tp ot eq ap cut).2.2
    apply arc_root D ap (by omega)
    apply dvd_trans _ (aty_lift oe dv)
    rw [eq]
    exact dvd_mul_of_dvd_right cut _
  by_cases qp : Q.Prime
  · obtain ⟨_,paid,child⟩ := arc_single D seed big res qp eq
    have mem := root Q qp dvd_rfl
    have pos : 0<(basinRoots W).card := card_pos.mpr ⟨Q,mem⟩
    exact ⟨Q,mem,paid,Nat.add_le_add pos child⟩
  have sq : Squarefree Q := (aph_squarefree D seed tp.pos).squarefree_of_dvd
    (by rw [eq];exact dvd_mul_left _ _)
  obtain ⟨r,rp,rd,_,z,zm,_,zd⟩ := aph_paid D seed big ot eq
  obtain ⟨u,up,ud,ne⟩ := aph_other sq qp rp rd
  have rm := root r rp rd
  have two : 1<(basinRoots W).card := one_lt_card.mpr ⟨r,rm,u,root u up ud,ne⟩
  exact ⟨r,rm,arc_paid D zm zd,by omega⟩

theorem arc_complete (D : Data n S) (large : 17≤padicValNat 2 n) :
    let W := anchorForest n S
    let K := oddCost S (sourceForest n S 2)
    2≤W.card ∧ 1≤K ∧ 2≤K+(hueMersenne W).card := by
  intro W K
  obtain ⟨r,rm,paid,two⟩ := arc_paid_root D large
  have mr : r∈W := (mem_sdiff.mp rm).1
  have cost : 0<K := by
    unfold K
    rw [cost_by_vertex S (sourceForest n S 2)]
    exact paid.trans_le (single_le_sum (f:=fun p => oddCost S {p}) (fun _ _ => Nat.zero_le _)
      (show r∈sourceForest n S 2 from (mem_erase.mp mr).2))
  have sub : ordinaryChildren W r⊆W.biUnion (ordinaryChildren W) :=
    fun _ m => mem_biUnion.mpr ⟨r,mr,m⟩
  have size : 2≤W.card := by
    have high := two.trans (Nat.add_le_add_left (card_le_card sub) _)
    exact high.trans_eq (card_sdiff_add_card_eq_card (basin_inside W))
  have bud := arc_budget D (Y:={r}) (singleton_subset_iff.mpr mr)
    (by intro q h;rw [mem_singleton.mp h];exact paid)
  simp only [sum_singleton] at bud
  exact ⟨size,cost,two.trans bud⟩

#print axioms arc_paid_root
#print axioms arc_complete

end FiveSeedForest
