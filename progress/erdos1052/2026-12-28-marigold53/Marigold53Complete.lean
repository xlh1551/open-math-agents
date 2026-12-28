import Marigold53Bounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {b : Bool} {P G E S : Finset ℕ} {J L : List ℕ} {h : ChvVector} {u v : ℚ} {q n : ℕ}

/-- Taking a key moves it from the witness into the chosen list, preserving
both inclusions in the original selection and exact payment at 11 when low. -/
theorem mrg_split (ok : mrgPossible b P J (q::L) h u v) :
    mrgPossible b P J L h u v ∨ (gznFits h q ∧
      mrgPossible b P (q::J) L (gznSpend h q) (u * (1/lrwW q)) (v * llpCredit q)) := by
  obtain ⟨chosen, nd, keys, up, vp, A, orig, sub, budget, low, out, bin⟩ := ok
  rw [List.toFinset_cons] at keys sub
  have more := (List.nodup_cons.mp nd).2
  have head := keys (mem_insert_self ..)
  have tail : L.toFinset ⊆ lotAvail b := fun _ hm => keys (mem_insert_of_mem hm)
  by_cases hit : q ∈ A
  · right
    have pay (s : ℕ) : charge A s = (q+1).factorization s + charge (A.erase q) s := by
      rw [ffw_charge, ←add_sum_erase A _ hit, ffw_charge]
    have split (s : ℕ) (sm : s ∈ crlLabels 53) :
        (q+1).factorization s + charge (A.erase q) s ≤ fmtGet h s := by
      rw [←pay]
      exact budget s sm
    have room := gzn_fits (v := h) (q := q) (fun s sm =>
      (Nat.le_add_right _ _).trans (split s sm))
    refine ⟨room, ?_, more, tail, mul_pos up (zero_lt_one.trans_le (mrg_inv q)),
      mul_pos vp (mlw_cp head), A.erase q, (erase_subset q A).trans orig,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.toFinset_cons]
      exact insert_subset (orig hit) chosen
    · intro p pm
      obtain ⟨ne, am⟩ := mem_erase.mp pm
      exact (mem_insert.mp (sub am)).resolve_left ne
    · intro s sm
      rw [gzn_spend h q sm]
      have le := split s sm
      omega
    · intro on
      change charge (A.erase q) 11 = h.1 - (q+1).factorization 11
      rw [←low on, pay 11, Nat.add_sub_cancel_left]
    · rw [mul_assoc, mul_prod_erase A (fun p => 1/lrwW p) hit]
      exact out
    rw [mul_assoc, mul_prod_erase A llpCredit hit]
    exact bin
  left
  refine ⟨chosen, more, tail, up, vp, A, orig, ?_, budget, low, out, bin⟩
  intro p pm
  exact (mem_insert.mp (sub pm)).resolve_left (fun e => hit (e ▸ pm))

theorem mrg_leaf (ok : mrgPossible b P J [] h u v) :
    J.toFinset ⊆ P ∧ u ≤ 1 ∧ v ≤ 1 ∧ (b = true → h.1 = 0) := by
  refine ⟨ok.1, mrg_outside ok, ?_, ?_⟩
  · simpa [gznFloor] using mrg_binary ok
  intro on
  obtain ⟨_, _, _, _, _, A, _, sub, _, low, _, _⟩ := ok
  have empty : A = ∅ := by simpa using sub
  rw [←low on, empty, ffw_charge, sum_empty]

/-- The enumerator may choose any list representing the free selection G. -/
def mrgRoot (b : Bool) (P G : Finset ℕ) (h : ChvVector) : Prop :=
  fmtTotal h = 12 ∧ 2 * 2^fmtBits h < 3 * chvProduct 53 h ∧ G ⊆ lotFreeOf b ∧
  ∀ J : List ℕ, J.toFinset = G →
    mrgPossible b P J (lotPaidOf b) h (mlwOutside b h G) (mlwBinary h G)

theorem mrg_root (ok : mlwValid b h G E) : mrgRoot b (G ∪ E) G h :=
  ⟨ok.2.2.1, ok.2.2.2.1, ok.1, fun _ init => mrg_start ok init⟩

theorem mrg_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2)
    (rows : ChvVector → List (List ℕ))
    (cover : ∀ h G P, mrgRoot b P G h → ∃ A ∈ rows h, A.toFinset ⊆ P) :
    let h := chvVector (sourceForest n S 2) 53
    ∃ A ∈ rows h, Disjoint A.toFinset (kdnOutside n S b) :=
  mlw_transfer D large shape cost ha rows (fun h G E ok => cover h G (G ∪ E) (mrg_root ok))

#print axioms mrg_split
#print axioms mrg_leaf
#print axioms mrg_root
#print axioms mrg_complete

end FiveSeedForest
