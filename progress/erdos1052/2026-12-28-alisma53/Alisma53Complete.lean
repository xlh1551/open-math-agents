import Alisma53Prefix
import Alisma53Child

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

/-- A piece may restrict the candidate prime at any step. The index
passed to allow is the amount of fuel left after that step. -/
def aliNode (B C : List ℕ) (T U : ℕ → ℕ) (allow : ℕ → ℕ → Bool) : ℕ → AjuSearch
  | 0 => fun _ _ _ _ _ _ _ => false
  | f+1 => fun L j h k x y J =>
    let lo := ajuLow L h k x y
    let top := ajuTop h k x y
    ajuReady h x y && (decide (top ≤ lo) ||
      aliVisit B C T U (fun i t => !allow f (t-1) ||
        aliChild (aliNode B C T U allow f) j h k x y J i t) J lo top j h k x y)

/-- The gate selects catalogue numerators and exact remaining sizes.
The other predicate selects ordered primes within this piece. -/
def aliReserve (B C : List ℕ) (T U : ℕ → ℕ) (k f : ℕ)
    (gate : ℕ → ℕ → Bool) (permit : ℕ → ℕ → ℕ → ℕ → Bool) : NglFinish := fun j x y J =>
  (List.range (j-k)).all fun a =>
    let h := k+1+a
    Bool.not (gate x h) || ajuCut j h (k+1) x y ||
      aliNode B C T U (permit x h) f 58000 j h (k+1) x y J

def aliPart (B C : List ℕ) (T U : ℕ → ℕ) (k f : ℕ)
    (gate : ℕ → ℕ → Bool) (permit : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  zzpRoot (aliReserve B C T U k f gate permit) (k+1) (2^24)

variable {B C J : List ℕ} {T U : ℕ → ℕ} {n f L j h k x y : ℕ} {S Y : Finset ℕ}

/-- A genuine state determines a sequence of minima before choosing
a piece. Every piece permitting that sequence must escape rejection.
When the interval guard fails, the search already returns false. -/
theorem ali_node (cert35 : aliCertified B T 35) (cert44 : aliCertified C U 44)
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : ord53State n S Y L j h k x y J) (big : 16657 < L) :
    ∃ path : ℕ → ℕ, ∀ allow : ℕ → ℕ → Bool, (∀ d < f, allow d (path d) = true) →
      aliNode B C T U allow f L j h k x y J = true → False := by
  induction f generalizing Y L j h k x y J with
  | zero => exact ⟨id, fun _ _ test => Bool.false_ne_true test⟩
  | succ f ih =>
    by_cases ready : ajuReady h x y = true
    · obtain ⟨p, pm, least, low, high⟩ := aju_interval D large cost at60 state ready
      obtain ⟨step, next⟩ := ord53_step D large cost at60 state pm least low high
      have lower : L ≤ ajuLow L h k x y :=
        (le_max_left _ _).trans (le_max_left _ _)
      have tall := big.trans_le (lower.trans low)
      obtain ⟨path, ihit⟩ := ih next (Nat.lt_succ_of_lt tall)
      refine ⟨fun d => if d = f then p else path d, ?_⟩
      intro allow permits test
      have here : allow f p = true := by simpa only [if_true] using permits f (by omega)
      have rest (d : ℕ) (lt : d < f) : allow d (path d) = true := by
        simpa only [if_neg lt.ne] using permits d (by omega)
      simp only [aliNode, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at test
      have lt := (Nat.lt_succ_of_le low).trans_le high
      have visit := test.2.resolve_left lt.not_ge
      have actual := ali_visit cert35 cert44 D large cost at60 step next visit
      simp only [Nat.add_sub_cancel, here, Bool.not_true, Bool.false_or,
        ali_child D large cost at60 step tall next] at actual
      exact ihit allow rest actual
    refine ⟨id, ?_⟩
    intro allow _ test
    rw [aliNode, Bool.and_eq_true] at test
    exact ready test.1

/-- Each choice of prefix numerator, size and sequence of minima need
only be covered by one successful piece. No disjointness is required. -/
theorem ali_bound (cert35 : aliCertified B T 35) (cert44 : aliCertified C U 44)
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pieces : ∀ (x h : ℕ) (path : ℕ → ℕ),
      ∃ (gate : ℕ → ℕ → Bool) (permit : ℕ → ℕ → ℕ → ℕ → Bool),
        gate x h = true ∧ (∀ d < f, permit x h d (path d) = true) ∧
        aliPart B C T U k f gate permit = true) :
    (adoRoots n S).card ≤ k := by
  by_contra! many
  obtain ⟨j,x,y,J,h,lo,hi,state,all⟩ := ali_prefix D large cost at60 many
  obtain ⟨path, reject⟩ := ali_node (f := f) cert35 cert44 D large cost at60 state (by decide)
  obtain ⟨gate,permit,enter,permits,test⟩ := pieces x h path
  have done := all (aliReserve B C T U k f gate permit) test
  have hit := List.all_eq_true.mp done (h-(k+1)) (List.mem_range.mpr (by omega))
  change (!gate x (k+1+(h-(k+1))) || ajuCut j (k+1+(h-(k+1))) (k+1) x y ||
    aliNode B C T U (permit x (k+1+(h-(k+1)))) f 58000 j (k+1+(h-(k+1))) (k+1) x y J) =
      true at hit
  rw [Nat.add_sub_of_le lo, enter, Bool.not_true, aju_cut D large cost at60 state,
    Bool.false_or, Bool.false_or] at hit
  exact reject (permit x h) permits hit

/-- Common special case with all ordered primes permitted. -/
def aliGroup (B C : List ℕ) (T U : ℕ → ℕ) (k f : ℕ)
    (route : ℕ → ℕ → ℕ) (s : ℕ) : Bool :=
  aliPart B C T U k f (fun x h => route x h == s) (fun _ _ _ _ => true)

theorem ali_groups (cert35 : aliCertified B T 35) (cert44 : aliCertified C U 44)
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (route : ℕ → ℕ → ℕ) (pieces : ∀ x h, aliGroup B C T U k f route (route x h) = true) :
    (adoRoots n S).card ≤ k := by
  apply ali_bound (f := f) cert35 cert44 D large cost at60
  intro x h _
  exact ⟨fun u v => route u v == route x h, fun _ _ _ _ => true,
    beq_self_eq_true _, fun _ _ => rfl, pieces x h⟩

#print axioms ali_node
#print axioms ali_bound
#print axioms ali_groups

end FiveSeedForest
