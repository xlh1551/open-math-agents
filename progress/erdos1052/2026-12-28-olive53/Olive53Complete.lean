import Olive53Tier

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n L j u v : ℕ} {b : Bool} {S Y F : Finset ℕ} {r : ℚ}

/-- Install a continuation working on the reduced residual fraction.
Its arguments are j, u, v and the available children, with v/u = U/r. -/
def olvWrap (b : Bool) (h : ChvVector) (finish : NglFinish) : NglFinish :=
  fun j x y J =>
    let z := olvReduce (x*nmxDen b h) (y*nmxNum b h)
    finish j z.1 z.2 J

def olvReached (finish : NglFinish) (b : Bool) (n : ℕ) (S : Finset ℕ) (L : ℕ) : Prop :=
  let O := kdnOutside n S b
  ∃ (j u v : ℕ) (J : List ℕ) (r : ℚ), gerRep v u (kdnU n S b / r) ∧
    nerTail b (kdnM n S) O (nrxPrefix O L) L j r J.toFinset ∧ finish j u v J = true

theorem olv_reached (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (finish : NglFinish) :
    let h := chvVector (sourceForest n S 2) 53
    nglReached (olvWrap b h finish) b h L (kdnOutside n S b) → olvReached finish b n S L := by
  intro h
  rintro ⟨j,x,y,J,r,price,tail,test⟩
  have bits : fmtBits h = kdnM n S := (mlw_index D shape).2.1
  rw [bits] at tail
  have rp : 0 < r := by
    rw [tail.2.1]
    exact (kdn_positive D b).trans (kdn_interval D large ha hb tail.1).1
  have target : gerRep (nmxNum b h) (nmxDen b h) (kdnU n S b) := by
    rw [←nrx_index D shape]
    exact nmx_target b h
  exact ⟨j,_,_,J,r,olv_start target price rp,tail,test⟩

def olvShort (L : ℕ) : NglFinish := fun j u v _ => olvStop L j u v

def olvCheck (b : Bool) (h : ChvVector) (M : List (List ℕ)) : Bool :=
  nglCheck (olvWrap b h (olvShort 22000)) b h M

theorem olv_continue (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (tail : nerTail b (kdnM n S) (kdnOutside n S b) Y L j r F)
    (rep : gerRep v u (kdnU n S b / r)) :
    olvStop L j u v = false :=
  olv_stop rep (olv_bound D large shape ha hb tail rep)

/-- The same group fails the short test and supplies a reduced fraction
and child list for any stronger continuation whose search succeeds. -/
theorem olv_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    ∃ M, (h,M) ∈ mmxGroups b ∧ olvCheck b h M = false ∧ ∀ finish : NglFinish,
      nglCheck (olvWrap b h finish) b h M = true → olvReached finish b n S 22000 := by
  intro h
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  obtain ⟨M, hit, reach⟩ := ngl_groups D large shape cost ha
  have transfer (finish : NglFinish) (test : nglCheck (olvWrap b h finish) b h M = true) :
      olvReached finish b n S 22000 :=
    olv_reached D large shape ha hb finish (reach _ test)
  refine ⟨M, hit, ?_, transfer⟩
  cases eq : olvCheck b h M with
  | false => rfl
  | true =>
    obtain ⟨j,u,v,J,r,rep,tail,success⟩ := transfer (olvShort 22000) eq
    exact (Bool.false_ne_true ((olv_continue D large shape ha hb tail rep).symm.trans success)).elim

#print axioms olv_reached
#print axioms olv_continue
#print axioms olv_complete

end FiveSeedForest
