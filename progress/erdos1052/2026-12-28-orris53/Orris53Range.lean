import Orris53Scale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {L j u v k H R n : ℕ} {r : ℚ} {b : Bool} {S Y F : Finset ℕ}

def orrBot (L u v : ℕ) : ℕ := max L (v/(u-v)+1)

/-- The top endpoint bounds the shift p+1 inclusively. -/
def orrTop (j u v k R : ℕ) : ℕ :=
  let y := u*2^500*(R-(k+1))
  min R ((j-(k+1))*y/(y-v*(2^500+1)*R))

def orrGood (L j u v k H R : ℕ) : Bool :=
  decide (L ≤ R) && decide (v < u) && decide (k+1 ≤ j) && decide (j ≤ R) &&
    decide (u*R^(j-k) ≤ 2^H) && (v*(2^500+1)*R).blt (u*2^500*(R-j))

/-- Data required at a node of a continuation with an exact residual
budget and a possibly unreduced representation of U/r. -/
def orrState (n : ℕ) (S : Finset ℕ) (b : Bool) (Y : Finset ℕ)
    (L j u v : ℕ) (F : Finset ℕ) : Prop :=
  ∃ r : ℚ, nerTail b (kdnM n S) (kdnOutside n S b) Y L j r F ∧ gerRep v u (kdnU n S b / r)

/-- The cost bound applies to the whole shift. The ordinary prime factors
of the shift all occur in the available set. -/
def orrStep (O Y F S : Finset ℕ) (lo top c p : ℕ) : Prop :=
  p ∈ O \ Y ∧ (∀ q ∈ O \ Y, p ≤ q) ∧ lo ≤ p ∧ p+1 ≤ top ∧
    p.Prime ∧ p%6 = 1 ∧ 1 ≤ branchCost p ∧ branchCost p ≤ c ∧
    (p+1).primeFactors ⊆ insert 2 (S ∪ F)

theorem orr_top (rp : 0 < r) {U : ℚ} (rep : gerRep v u (U/r))
    (kj : k+1 ≤ j) (jr : j ≤ R)
    (cut : v*(2^500+1)*R < u*2^500*(R-j))
    {p : ℕ} (pr : p < R) (bounds : kdnGap p R j k r U) :
    p+1 ≤ orrTop j u v k R := by
  have tr : v*(2^500+1)*R < u*2^500*(R-(k+1)) :=
    cut.trans_le (Nat.mul_le_mul_left _ (by omega))
  refine le_min pr (orr_upper (c := j-(k+1)) rp (orr_price rep) tr ?_)
  rw [Nat.cast_sub (kj.trans jr), Nat.cast_add, Nat.cast_one]
  exact bounds.2.2

theorem orr_range (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (state : orrState n S b Y L j u v F) (fit : kdnFits H k)
    (good : orrGood L j u v k H R = true) :
    ∃ p, orrStep (kdnOutside n S b) Y F S (orrBot L u v) (orrTop j u v k R) (j-(k+1)) p := by
  simp only [orrGood, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at good
  obtain ⟨⟨⟨⟨⟨_, vu⟩, kj⟩, jr⟩, cap⟩, cut⟩ := good
  obtain ⟨r, ⟨sub, ratio, free, spent, lo⟩, rep⟩ := state
  subst r
  have rp := (kdn_positive D b).trans (kdn_interval D large ha hb sub).1
  have high := orr_force rp (orr_price rep) jr cut
  have bound := (Nat.mul_le_mul_right _ (kdn_fraction rep.1 rep.2.symm)).trans cap
  obtain ⟨p,pm,least,pr,prime,res,one,paid,kids,bounds⟩ :=
    kdn_gap D large shape ha hb sub spent.ge (by omega : 0 < R) bound fit high
  have low := orr_lower rp rep vu bounds.1
  have top := orr_top rp rep kj jr cut pr bounds
  refine ⟨p,pm,least,max_le (lo p pm) low,top,prime,res,one,by omega,?_⟩
  intro q qm
  rcases mem_insert.mp (kids qm) with two|other
  · exact mem_insert.mpr (Or.inl two)
  apply mem_insert_of_mem
  apply mem_union.mpr
  exact (mem_union.mp other).imp_right fun ym =>
    free.2 p pm q ym (Nat.dvd_of_mem_primeFactors qm)

#print axioms orr_top
#print axioms orr_range

end FiveSeedForest
