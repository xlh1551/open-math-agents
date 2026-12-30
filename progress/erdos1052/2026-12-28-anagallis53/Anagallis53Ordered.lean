import Anagallis53Interval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {K R n f L j h k x y : ℕ} {S Y : Finset ℕ} {J : List ℕ}

/-- Choose an ordered path before choosing a selector. Each successful
step on a true remainder would have to take its least prime. A failed
guard or exhausted fuel already returns false for every selector. -/
theorem anx_node (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : anxState K R n S Y L j h k x y J) (big : 16657 < L) :
    ∃ path : ℕ → ℕ, ∀ allow : ℕ → ℕ → Bool, (∀ d < f, allow d (path d) = true) →
      anxNode K R allow f L j h k x y J = true → False := by
  induction f generalizing Y L j h k x y J with
  | zero => exact ⟨id, fun _ _ test => Bool.false_ne_true test⟩
  | succ f ih =>
    by_cases ready : ajuReady h x y = true
    · obtain ⟨p, pm, least, low, high⟩ := anx_interval D large cost at60 state ready
      have lt := (Nat.lt_succ_of_le low).trans_le high
      by_cases cap : anxTop K R h x y < R
      · obtain ⟨step, next⟩ := anx_step D large cost at60 state pm least low high cap
        have lower : L ≤ orrBot L (ajuU x) (ajuV y) := le_max_left _ _
        have tall := big.trans_le (lower.trans low)
        obtain ⟨path, ihit⟩ := ih next (Nat.lt_succ_of_lt tall)
        refine ⟨fun d => if d = f then p else path d, ?_⟩
        intro allow permits test
        have here : allow f p = true := by simpa only [if_true] using permits f (by omega)
        have rest (d : ℕ) (small : d < f) : allow d (path d) = true := by
          simpa only [if_neg small.ne] using permits d (by omega)
        simp only [anxNode, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at test
        have visit := (test.2.resolve_left lt.not_ge).2
        have shape := (scl_equality D large cost).1
        have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
        have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
        have actual := oxs_complete D shape ha hb step visit
        simp only [Nat.add_sub_cancel, here, Bool.not_true, Bool.false_or,
          ali_child D large cost at60 step tall next.1] at actual
        exact ihit allow rest actual
      refine ⟨id, ?_⟩
      intro allow _ test
      simp only [anxNode, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at test
      exact cap (test.2.resolve_left lt.not_ge).1
    refine ⟨id, ?_⟩
    intro allow _ test
    rw [anxNode, Bool.and_eq_true] at test
    exact ready test.1

#print axioms anx_node

end FiveSeedForest
