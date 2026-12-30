import Anagallis53Search

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {K R n L j h k x y p : ℕ} {r A : ℚ} {S Y : Finset ℕ} {J : List ℕ}

/-- Bound the shift at the minimum using both the whole remainder
and a reserve of K factors with lower bound R. -/
theorem anx_top (rp : 0 < r) (rep : gerRep (ajuV y*(2^500+1)) (ajuU x*2^500) (A/r))
    (cut : ajuV y*(2^500+1) < ajuU x*2^500)
    (all : r * nrxPart p^h ≤ A)
    (some : r * (nrxPart p^(h-K) * nrxPart R^K) ≤ A) :
    p+1 ≤ anxTop K R h x y := by
  have first : p+1 ≤ h*(ajuU x*2^500)/(ajuU x*2^500-ajuV y*(2^500+1)) := by
    have upper : ((p:ℚ)+1)*(r*1-A) ≤ h*r*1 := by
      apply kdn_endpoint (R := 1) (l := 0) rp.le zero_le_one (by rw [pow_zero])
      rw [pow_zero, mul_one]
      exact all
    have one : gerRep 1 1 1 := by norm_num [gerRep]
    simpa only [mul_one] using aju_scale rp rep one (by simpa only [mul_one] using cut) upper
  unfold anxTop
  dsimp only
  split
  · rename_i strict
    exact le_min first (aju_scale rp rep (ger_pow (nmx_part R) K) strict
      (kdn_endpoint rp.le (pow_nonneg (ner_part _) _) le_rfl some))
  exact first

#print axioms anx_top

/-- A ready node contains the true minimum in its interval. The
large-prime count is independent of the root count k. -/
theorem anx_interval (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : anxState K R n S Y L j h k x y J) (ready : ajuReady h x y = true) :
    ∃ p ∈ kdnOutside n S false \ Y, (∀ q ∈ kdnOutside n S false \ Y, p ≤ q) ∧
      orrBot L (ajuU x) (ajuV y) ≤ p ∧ p+1 ≤ anxTop K R h x y := by
  obtain ⟨⟨size, _, r, price, sub, ratio, _, _, lo⟩, many⟩ := state
  subst r
  obtain ⟨hp, cut⟩ := of_decide_eq_true ready
  let P := kdnOutside n S false \ Y
  obtain ⟨p, pm, least⟩ := P.exists_min_image id (card_pos.mp (hp.trans_le size.ge))
  have below : ∀ q ∈ P, p ≤ q := least
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  obtain ⟨strict, upper⟩ := kdn_interval D large ha hb sub
  have rp := (kdn_positive D false).trans strict
  have target : gerRep (nmxNum false tmxH50.1) (nmxDen false tmxH50.1) (kdnU n S false) := by
    rw [tgn_target D large cost at60]
    exact nmx_target false tmxH50.1
  have rep : gerRep (ajuV y) (ajuU x) (kdnU n S false / arnRatio Y) := gyp_div target price rp
  refine ⟨p,pm,below,max_le (lo p pm) ?_,?_⟩
  · have vu := nmx_strict target price strict
    rw [Nat.blt_eq, mul_comm y, mul_comm x] at vu
    apply orr_lower rp rep vu
    obtain ⟨m, miss⟩ := mem_sdiff.mp pm
    have start := (kdn_interval D large ha hb (insert_subset m sub)).1
    rw [arnRatio, prod_insert miss, mul_comm, ←mul_div_assoc, lt_div_iff₀ (by positivity)] at start
    unfold arnRatio
    linarith only [start]
  · apply anx_top rp (orr_price rep) cut
    · exact (mul_le_mul_of_nonneg_left (ecp_coarse size.le below) rp.le).trans upper
    refine (mul_le_mul_of_nonneg_left ?_ rp.le).trans upper
    cases K with
    | zero =>
      rw [pow_zero, mul_one, Nat.sub_zero]
      exact ecp_coarse size.le below
    | succ l =>
      have count : l < (P.filter fun q => R ≤ q).card := many
      exact (kdn_floor size.le below count).2

#print axioms anx_interval

end FiveSeedForest
