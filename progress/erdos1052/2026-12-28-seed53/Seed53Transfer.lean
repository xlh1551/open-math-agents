import Seed53Reserve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S G P : Finset ℕ} {b : Bool}

/-- The free and paid choices come from the same actual forest. -/
def sdqRoot (b : Bool) (P G : Finset ℕ) (h : ChvVector) : Prop :=
  fmtTotal h = 13 ∧ 2 * 2^fmtBits h < 3 * chvProduct 53 h ∧ G ⊆ lotFreeOf b ∧
  ∀ J : List ℕ, J.toFinset = G →
    mrgPossible b P J (lotPaidOf b) h (mlwOutside b h G) (mlwBinary h G)

theorem sdq_root (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 13)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    Disjoint (lotChosen n S) (kdnOutside n S b) ∧ ∃ G, sdqRoot b (lotChosen n S) G h := by
  intro h
  let T := sourceForest n S 2
  let X := lotChosen n S
  let G := X ∩ lotFreeOf b
  let E := X ∩ (lotPaidOf b).toFinset
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have sub : X ⊆ lotAvail b := lot_avail (lvd_skip D large ha hb)
  have budget : ∀ s : ℕ, charge X s ≤ charge T s := by
    intro s
    rw [ffw_charge,ffw_charge]
    exact sum_le_sum_of_subset (fun _ m => mem_of_mem_erase (lot_inside n S m))
  obtain ⟨prod,bits,rate⟩ := mlw_index D shape
  obtain ⟨dis,join⟩ := lot_parts sub
  have split : X = G ∪ E := by rw [union_comm]; exact join.symm
  have free : G ⊆ lotFreeOf b := inter_subset_right
  have pay (s : ℕ) (sm : s ∈ crlLabels 53) : charge X s = charge E s :=
    mlw_paid free split dis.symm sm
  refine ⟨disjoint_left.mpr (fun _ m => disjoint_left.mp (lvd_disjoint n S b)
    (lot_inside n S m)),G,?_,?_,free,?_⟩
  · rw [fmt_count,←shape]
    exact cost
  · rw [bits,prod]
    exact chv_lower D
  intro J init
  refine ⟨?_,(lot_size b).2.1,?_,mlw_out_pos b h G,mlw_binary_pos h free,
    E,inter_subset_left,inter_subset_right,?_,?_,mlw_outside sub split dis.symm ?_,
    mlw_binary free split dis.symm budget ?_⟩
  · rw [init]
    exact inter_subset_left
  · rw [lot_split]
    exact subset_union_left
  · intro s sm
    rw [fmt_get T sm,←pay s sm]
    exact budget s
  · intro on
    rw [←pay 11 (by decide)]
    exact lvd_charge D large (ha.mp on) lot_keys
  · rw [rate,bits]
    exact sdq_outside D large shape (cost.le.trans (by decide : 13 ≤ 14)) ha
  rw [rate]
  exact lot_binary D shape (eut_binary D large).2

/-- The row family is a parameter. The existing paid integer table,
free flags, suffix tests and normalization are unchanged. -/
def sdqStart (b : Bool) (rows : ChvVector → List (List ℕ)) (p q r s t : ℕ) : Bool :=
  let v : ChvVector := (p,q,r,s,t)
  let m := fmtBits v
  let h := 2*2^m
  let k := 3*chvProduct 53 v
  Bool.not (h.blt k) || (
  let d := 14000^m
  let e := 14001^m
  let den := gypDen p q r s t
  let mu := gypNum .primary p q r s t
  (mmxFlags b).all (fun g => mttRun b (rows v) (mswRows b) g.keys (g.o*h*d) (g.od*k*e)
    (g.a*k*den) (g.ad*h*mu) p q r s t))

theorem sdq_start {p q r s t : ℕ} {rows : ChvVector → List (List ℕ)}
    (test : sdqStart b rows p q r s t = true) (root : sdqRoot b P G (p,q,r,s,t)) :
    ∃ A ∈ rows (p,q,r,s,t), A.toFinset ⊆ P := by
  have hit : (2*2^fmtBits (p,q,r,s,t) : ℕ).blt (3*chvProduct 53 (p,q,r,s,t)) = true := by
    rw [Nat.blt_eq]
    exact root.2.1
  simp only [sdqStart,hit,Bool.not_true,Bool.false_or] at test
  obtain ⟨g,mem,eq,flag⟩ := mmx_pick root.2.2.1
  subst G
  exact mtt_sound (msw_complete b) (root.2.2.2 g.keys rfl) (mmx_inputs p q r s t flag)
    (List.all_eq_true.mp test g mem)

/-- At cost thirteen the first three charges use base fourteen. -/
def sdqBatch (b : Bool) (rows : ChvVector → List (List ℕ)) (lo hi : ℕ) : Bool :=
  gypTo (fun j =>
    let z := j+lo
    let p := z/196
    let q := z/14%14
    let r := z%14
    Nat.blt 13 (p+q+r) ||
      gypTo (fun s => sdqStart b rows p q r s (13-p-q-r-s)) (13-p-q-r)) (hi-lo)

theorem sdq_batch {lo hi p q r s t : ℕ} {rows : ChvVector → List (List ℕ)}
    (ok : sdqBatch b rows lo hi = true)
    (left : lo ≤ 196*p+14*q+r) (right : 196*p+14*q+r ≤ hi)
    (cost : fmtTotal (p,q,r,s,t) = 13) :
    sdqStart b rows p q r s t = true := by
  simp only [fmtTotal] at cost
  unfold sdqBatch at ok
  have z := gyp_to ok (show 196*p+14*q+r-lo ≤ hi-lo by omega)
  dsimp only at z
  rw [Nat.sub_add_cancel left,
    show (196*p+14*q+r)/196 = p by omega,
    show (196*p+14*q+r)/14 = 14*p+q by omega,
    show (14*p+q)%14 = q by omega,
    show (196*p+14*q+r)%14 = r by omega,
    ger_blt (show p+q+r ≤ 13 by omega),Bool.false_or] at z
  have leaf := gyp_to z (show s ≤ 13-p-q-r by omega)
  rwa [show 13-p-q-r-s = t by omega] at leaf

def sdqCover (blocks : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ List.range 14, ∀ q ∈ List.range (14-p), ∀ r ∈ List.range (14-p-q),
    ∃ z ∈ blocks, z.1 ≤ 196*p+14*q+r ∧ 196*p+14*q+r ≤ z.2

instance sdqCoverDec (blocks : List (ℕ × ℕ)) : Decidable (sdqCover blocks) := by
  unfold sdqCover
  infer_instance

theorem sdq_cover (rows : ChvVector → List (List ℕ))
    (blocks : List (ℕ × ℕ)) (cover : sdqCover blocks)
    (tests : ∀ z ∈ blocks, sdqBatch b rows z.1 z.2 = true) :
    ∀ h G P, sdqRoot b P G h → ∃ A ∈ rows h, A.toFinset ⊆ P := by
  rintro ⟨p,q,r,s,t⟩ G P root
  have cost := root.1
  simp only [fmtTotal] at cost
  have hp : p ∈ List.range 14 := List.mem_range.mpr (by omega)
  have hq : q ∈ List.range (14-p) := List.mem_range.mpr (by omega)
  have hr : r ∈ List.range (14-p-q) := List.mem_range.mpr (by omega)
  obtain ⟨z,hit,left,right⟩ := cover p hp q hq r hr
  exact sdq_start (sdq_batch (tests z hit) left right root.1) root

/-- A proposed classification only needs to cover the actual choices
from below. Every key in the resulting mask is absent outside. -/
theorem sdq_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 13)
    (ha : b = true ↔ n.factorization 11 = 2)
    (rows : ChvVector → List (List ℕ))
    (blocks : List (ℕ × ℕ)) (cover : sdqCover blocks)
    (tests : ∀ z ∈ blocks, sdqBatch b rows z.1 z.2 = true) :
    let h := chvVector (sourceForest n S 2) 53
    ∃ A ∈ rows h, A.toFinset ⊆ lotChosen n S ∧ Disjoint A.toFinset (kdnOutside n S b) := by
  obtain ⟨sep,G,root⟩ := sdq_root D large shape cost ha
  obtain ⟨A,mem,sub⟩ := sdq_cover rows blocks cover tests _ G _ root
  exact ⟨A,mem,sub,disjoint_left.mpr (fun _ m => disjoint_left.mp sep (sub m))⟩

#print axioms sdq_root
#print axioms sdq_start
#print axioms sdq_batch
#print axioms sdq_cover
#print axioms sdq_complete

end FiveSeedForest
