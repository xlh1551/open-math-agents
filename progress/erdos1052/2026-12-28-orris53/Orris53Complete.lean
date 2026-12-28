import Orris53Range

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n L j u v p lo top c : ℕ} {S Y : Finset ℕ} {b : Bool} {J : List ℕ}

def orrFree (p : ℕ) (J : List ℕ) : List ℕ :=
  p :: J.filter fun q => (p+1)%q != 0

theorem orr_free (p : ℕ) (J : List ℕ) :
    (orrFree p J).toFinset = nerAfter p J.toFinset := by
  ext q
  simp [orrFree, nerAfter, Nat.dvd_iff_mod_eq_zero]
  tauto

/-- A continuation is called with the next lower bound, budget,
reduced denominator, numerator and available ordinary children. -/
abbrev OrrSearch := ℕ → NglFinish

def orrChild (go : OrrSearch) (j u v : ℕ) (J : List ℕ) (p i : ℕ) : Bool :=
  let z := olvReduce (u*p) (v*(p+1))
  go (p+1) (j-i) z.1 z.2 (orrFree p J)

theorem orr_next (D : Data n S) (state : orrState n S b Y L j u v J.toFinset)
    (step : orrStep (kdnOutside n S b) Y J.toFinset S lo top c p)
    (room : c ≤ j) :
    let z := olvReduce (u*p) (v*(p+1))
    orrState n S b (insert p Y) (p+1) (j-branchCost p) z.1 z.2 (orrFree p J).toFinset := by
  intro z
  obtain ⟨r,tail,rep⟩ := state
  obtain ⟨pm,least,_,_,prime,_,_,cost,_⟩ := step
  have sep : nerSep (kdnOutside n S b) := fun _ a _ f _ h => lvd_unique D a f h
  rw [orr_free]
  exact ⟨_, ner_next sep tail pm least (cost.trans room), olv_take rep prime.pos⟩

/-- The callback receives lo, top and c. It must cover every admissible
least prime p with lo ≤ p, p+1 ≤ top and branchCost p ≤ c. -/
abbrev OrrVisit := ℕ → ℕ → ℕ → Bool

def orrTrial (visit : OrrVisit) (L j u v k H : ℕ) : Bool :=
  let R := olvRadius j u k H
  let low := orrBot L u v
  let high := orrTop j u v k R
  let c := j-(k+1)
  orrGood L j u v k H R &&
    (decide (high ≤ low) || decide (c = 0) || visit low high c)

def orrRun (visit : OrrVisit) (L j u v : ℕ) : Bool :=
  olvStop L j u v || olvLevels.any fun t => orrTrial visit L j u v t.1 t.2

/-- A successful test on a feasible state passes an actual least prime
to a successful callback. In particular an empty interval is impossible. -/
theorem orr_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (state : orrState n S b Y L j u v J.toFinset) {visit : OrrVisit}
    (test : orrRun visit L j u v = true) :
    ∃ lo top c p, L ≤ lo ∧ c ≤ j ∧ orrStep (kdnOutside n S b) Y J.toFinset S lo top c p ∧
      visit lo top c = true := by
  have stop : olvStop L j u v = false := by
    obtain ⟨_,tail,rep⟩ := state
    exact olv_continue D large shape ha hb tail rep
  rw [orrRun, stop, Bool.false_or] at test
  obtain ⟨t, member, success⟩ := List.any_eq_true.mp test
  simp only [orrTrial, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at success
  obtain ⟨p,step⟩ := orr_range D large shape ha hb state (olv_levels t member) success.1
  refine ⟨_, _, _, p, le_max_left _ _, Nat.sub_le _ _, step, ?_⟩
  rcases success.2 with (empty | zero) | done
  · exact ((lt_of_le_of_lt step.2.2.1 step.2.2.2.1).not_ge empty).elim
  · obtain ⟨_,_,_,_,_,_,one,paid,_⟩ := step
    omega
  exact done

#print axioms orr_free
#print axioms orr_next
#print axioms orr_complete

end FiveSeedForest
