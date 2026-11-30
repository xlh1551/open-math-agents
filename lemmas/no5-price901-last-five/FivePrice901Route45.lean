import FivePrice901RouteSound
import FivePrice901LargeWeightsSound
import FivePrice901Route45Weights0
import FivePrice361LargeMersenneTail
import FivePrice901Route45Primes
import FivePrice901Route45Case0
import FivePrice901Route45Case1
import FivePrice901Route45Case2
import FivePrice901Route45Case3
import FivePrice901Route45Case4

namespace Price901Route.Stage45
open FiveSeedForest FiveNoFive FermatSquarefree Finset Price901Route
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000

def priorCuts : List (List ℕ) := [Case0.row.initial,Case1.row.initial,Case2.row.initial,Case3.row.initial,Case4.row.initial]

private structure Weighted where
  row : Price901SmallWeights.Row
  arithmetic : Price901SmallWeights.largeArithmetic 45 (8/(21*(2:ℚ)^59)) row
  shapes : Price901SmallWeights.largeShapeCheck 45 row

private def rejected : List Weighted := [
  ⟨Price901SmallWeights.Stage45.row0,Price901SmallWeights.Stage45.row0Arithmetic,Price901SmallWeights.Stage45.row0Shapes⟩,
  ⟨Price901SmallWeights.Stage45.row1,Price901SmallWeights.Stage45.row1Arithmetic,Price901SmallWeights.Stage45.row1Shapes⟩,
  ⟨Price901SmallWeights.Stage45.row2,Price901SmallWeights.Stage45.row2Arithmetic,Price901SmallWeights.Stage45.row2Shapes⟩,
  ⟨Price901SmallWeights.Stage45.row3,Price901SmallWeights.Stage45.row3Arithmetic,Price901SmallWeights.Stage45.row3Shapes⟩,
  ⟨Price901SmallWeights.Stage45.row4,Price901SmallWeights.Stage45.row4Arithmetic,Price901SmallWeights.Stage45.row4Shapes⟩,
  ⟨Price901SmallWeights.Stage45.row5,Price901SmallWeights.Stage45.row5Arithmetic,Price901SmallWeights.Stage45.row5Shapes⟩,
  ⟨Price901SmallWeights.Stage45.row6,Price901SmallWeights.Stage45.row6Arithmetic,Price901SmallWeights.Stage45.row6Shapes⟩]

private theorem no_weighted_extension {n d : ℕ} {S : Finset ℕ} (F : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (large : 64≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=901)
    (t : List ℕ) (h : t.reverse∈rejected.map (fun c => c.row.cut))
    (eq : t.toFinset=(blockForest n S d).filter (·<2^45)) : False := by
  obtain ⟨c,_,matchCut⟩:=List.mem_map.mp h
  apply Price901SmallWeights.excludes_large_row F ids pr large cheap price c.row (by decide)
    (8/(21*(2:ℚ)^59)) (fun L props =>
      mersenne_weight_above_31 (fun r rm =>
        let ⟨prime,e,elo,odd,form⟩:=props r rm
        ⟨prime,e,(by omega),odd,form⟩)) c.arithmetic c.shapes
  rw [matchCut,List.toFinset_reverse,eq]

/-- The five candidate configurations at cutoff 2³⁹ have no
extension compatible with the abundance interval at cutoff 2⁴⁵. -/
theorem excludes_prior_cuts {n d : ℕ} {S : Finset ℕ} (F : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (large : 64≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=901) :
    ∀c∈priorCuts,(blockForest n S d).filter (·<2^39)≠c.toFinset := by
  intro c h
  simp only [priorCuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · intro initial
    have linked : ∀r∈Case0.row.pool, ∀q∈Case0.row.pool, Price361No127.links r q=true →
        q∈linkedPrimes := by decide +kernel
    have away : ∀q∈Case0.row.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ) :=
      by decide +kernel
    obtain ⟨t,hit,eq⟩ := route_classifies F ids pr large cheap price Case0.row
      (a:=39) (b:=45) (by decide) (by decide) (by decide) (by decide)
      initial (by decide +kernel) (by decide +kernel) (by decide +kernel)
      Case0.checkedCover Case0.checkedData (by decide +kernel)
      (fun r rm q qm edge => ⟨linked_prime q (linked r rm q qm edge),away q qm⟩) Case0.checkedWalk
    have h : ∀t∈Case0.row.leaves,t.reverse∈rejected.map (fun c => c.row.cut) := by decide +kernel
    exact no_weighted_extension F ids pr large cheap price t (h t hit) eq
  · intro initial
    have linked : ∀r∈Case1.row.pool, ∀q∈Case1.row.pool, Price361No127.links r q=true →
        q∈linkedPrimes := by decide +kernel
    have away : ∀q∈Case1.row.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ) :=
      by decide +kernel
    obtain ⟨t,hit,eq⟩ := route_classifies F ids pr large cheap price Case1.row
      (a:=39) (b:=45) (by decide) (by decide) (by decide) (by decide)
      initial (by decide +kernel) (by decide +kernel) (by decide +kernel)
      Case1.checkedCover Case1.checkedData (by decide +kernel)
      (fun r rm q qm edge => ⟨linked_prime q (linked r rm q qm edge),away q qm⟩) Case1.checkedWalk
    have h : ∀t∈Case1.row.leaves,t.reverse∈rejected.map (fun c => c.row.cut) := by decide +kernel
    exact no_weighted_extension F ids pr large cheap price t (h t hit) eq
  · intro initial
    have linked : ∀r∈Case2.row.pool, ∀q∈Case2.row.pool, Price361No127.links r q=true →
        q∈linkedPrimes := by decide +kernel
    have away : ∀q∈Case2.row.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ) :=
      by decide +kernel
    obtain ⟨t,hit,eq⟩ := route_classifies F ids pr large cheap price Case2.row
      (a:=39) (b:=45) (by decide) (by decide) (by decide) (by decide)
      initial (by decide +kernel) (by decide +kernel) (by decide +kernel)
      Case2.checkedCover Case2.checkedData (by decide +kernel)
      (fun r rm q qm edge => ⟨linked_prime q (linked r rm q qm edge),away q qm⟩) Case2.checkedWalk
    have h : ∀t∈Case2.row.leaves,t.reverse∈rejected.map (fun c => c.row.cut) := by decide +kernel
    exact no_weighted_extension F ids pr large cheap price t (h t hit) eq
  · intro initial
    have linked : ∀r∈Case3.row.pool, ∀q∈Case3.row.pool, Price361No127.links r q=true →
        q∈linkedPrimes := by decide +kernel
    have away : ∀q∈Case3.row.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ) :=
      by decide +kernel
    obtain ⟨t,hit,eq⟩ := route_classifies F ids pr large cheap price Case3.row
      (a:=39) (b:=45) (by decide) (by decide) (by decide) (by decide)
      initial (by decide +kernel) (by decide +kernel) (by decide +kernel)
      Case3.checkedCover Case3.checkedData (by decide +kernel)
      (fun r rm q qm edge => ⟨linked_prime q (linked r rm q qm edge),away q qm⟩) Case3.checkedWalk
    have h : ∀t∈Case3.row.leaves,t.reverse∈rejected.map (fun c => c.row.cut) := by decide +kernel
    exact no_weighted_extension F ids pr large cheap price t (h t hit) eq
  · intro initial
    have linked : ∀r∈Case4.row.pool, ∀q∈Case4.row.pool, Price361No127.links r q=true →
        q∈linkedPrimes := by decide +kernel
    have away : ∀q∈Case4.row.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ) :=
      by decide +kernel
    obtain ⟨t,hit,eq⟩ := route_classifies F ids pr large cheap price Case4.row
      (a:=39) (b:=45) (by decide) (by decide) (by decide) (by decide)
      initial (by decide +kernel) (by decide +kernel) (by decide +kernel)
      Case4.checkedCover Case4.checkedData (by decide +kernel)
      (fun r rm q qm edge => ⟨linked_prime q (linked r rm q qm edge),away q qm⟩) Case4.checkedWalk
    have h : ∀t∈Case4.row.leaves,t.reverse∈rejected.map (fun c => c.row.cut) := by decide +kernel
    exact no_weighted_extension F ids pr large cheap price t (h t hit) eq

end Price901Route.Stage45

#print axioms Price901Route.Stage45.excludes_prior_cuts
