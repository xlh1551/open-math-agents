import Agave53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

def ajuU (x : ℕ) := nmxDen false tmxH50.1*x
def ajuV (y : ℕ) := nmxNum false tmxH50.1*y

def ajuReady (h x y : ℕ) : Bool :=
  decide (0 < h ∧ ajuV y*(2^500+1) < ajuU x*2^500)

def ajuLow (L h k x y : ℕ) : ℕ :=
  max (orrBot L (ajuU x) (ajuV y)) (if h = k then 2^24+1 else 0)

/-- Two inclusive upper bounds on the shift. The second charges k
roots at the uniform threshold, leaving h-k factors at the least prime.
When h=k, a strict excess here makes the interval empty. -/
def ajuTop (h k x y : ℕ) : ℕ :=
  let a := ajuU x*2^500
  let d := ajuV y*(2^500+1)
  let t := a*(2^24)^k
  let b := d*(2^24+1)^k
  let first := h*a/(a-d)
  if b < t then min first ((h-k)*t/(t-b)) else first

variable {n L j h k x y p T R c a d : ℕ} {r z A : ℚ} {S Y : Finset ℕ} {J : List ℕ}

/-- Clear the exact tier price T/R in the linearized endpoint. -/
theorem aju_scale (rp : 0 < r) (rep : gerRep d a (A/r)) (tier : gerRep T R z)
    (cut : d*R < a*T) (upper : ((p:ℚ)+1)*(r*z-A) ≤ c*r*z) :
    p+1 ≤ c*(a*T)/(a*T-d*R) := by
  have pos : 0 < (R:ℚ) := by exact_mod_cast tier.1
  have eq : z*R = (T:ℚ) := (eq_div_iff pos.ne').mp tier.2.symm
  apply orr_upper rp rep cut
  have scaled := mul_le_mul_of_nonneg_right upper pos.le
  rwa [mul_assoc, sub_mul, mul_assoc r z, eq, mul_assoc ((c:ℚ)*r) z, eq] at scaled

theorem aju_top (rp : 0 < r) (rep : gerRep (ajuV y*(2^500+1)) (ajuU x*2^500) (A/r))
    (cut : ajuV y*(2^500+1) < ajuU x*2^500)
    (all : r * nrxPart p^h ≤ A)
    (some : r * (nrxPart p^(h-k) * nrxPart (2^24)^k) ≤ A) :
    p+1 ≤ ajuTop h k x y := by
  have first : p+1 ≤ h*(ajuU x*2^500)/(ajuU x*2^500-ajuV y*(2^500+1)) := by
    have upper : ((p:ℚ)+1)*(r*1-A) ≤ h*r*1 := by
      apply kdn_endpoint (R := 1) (l := 0) rp.le zero_le_one (by rw [pow_zero])
      rw [pow_zero, mul_one]
      exact all
    have one : gerRep 1 1 1 := by norm_num [gerRep]
    simpa only [mul_one] using aju_scale rp rep one (by simpa only [mul_one] using cut) upper
  unfold ajuTop
  dsimp only
  split
  · rename_i strict
    exact le_min first (aju_scale rp rep (ger_pow (nmx_part (2^24)) k) strict
      (kdn_endpoint rp.le (pow_nonneg (ner_part _) _) le_rfl some))
  exact first

/-- The minimum of a nonempty remainder lies in the computed interval.
The price must be strictly above the inflated target for the checker to
use a finite first endpoint. -/
theorem aju_interval (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : ord53State n S Y L j h k x y J) (ready : ajuReady h x y = true) :
    ∃ p ∈ kdnOutside n S false \ Y, (∀ q ∈ kdnOutside n S false \ Y, p ≤ q) ∧
      ajuLow L h k x y ≤ p ∧ p+1 ≤ ajuTop h k x y := by
  obtain ⟨size, roots, r, price, sub, ratio, _, _, lo⟩ := state
  subst r
  obtain ⟨hp, cut⟩ := of_decide_eq_true ready
  let P := kdnOutside n S false \ Y
  obtain ⟨p, pm, least⟩ := P.exists_min_image id (card_pos.mp (hp.trans_le size.ge))
  have below : ∀ q ∈ P, p ≤ q := least
  have inc : adoRoots n S \ Y ⊆ P := by
    rw [show P = (crdOutside n S \ S) \ Y by unfold P; rw [ado_outside]]
    intro q qm
    obtain ⟨member, miss⟩ := mem_sdiff.mp qm
    exact mem_sdiff.mpr ⟨(mem_filter.mp member).1, miss⟩
  have tall (q : ℕ) (qm : q ∈ adoRoots n S \ Y) : 2^24 < q :=
    (ado_root_mem D large cost at60 (mem_sdiff.mp qm).1).2
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  obtain ⟨strict, upper⟩ := kdn_interval D large ha hb sub
  have rp := (kdn_positive D false).trans strict
  have target : gerRep (nmxNum false tmxH50.1) (nmxDen false tmxH50.1) (kdnU n S false) := by
    rw [tgn_target D large cost at60]
    exact nmx_target false tmxH50.1
  have rep : gerRep (ajuV y) (ajuU x) (kdnU n S false / arnRatio Y) := gyp_div target price rp
  refine ⟨p,pm,below,max_le (max_le (lo p pm) ?_) ?_,?_⟩
  · have vu := nmx_strict target price strict
    rw [Nat.blt_eq, mul_comm y, mul_comm x] at vu
    apply orr_lower rp rep vu
    obtain ⟨m, miss⟩ := mem_sdiff.mp pm
    have start := (kdn_interval D large ha hb (insert_subset m sub)).1
    rw [arnRatio, prod_insert miss, mul_comm, ←mul_div_assoc, lt_div_iff₀ (by positivity)] at start
    unfold arnRatio
    linarith only [start]
  · split
    · rename_i eq
      have full := eq_of_subset_of_card_le inc (size.le.trans (eq.le.trans roots))
      exact tall p (full.symm ▸ pm)
    exact Nat.zero_le _
  · apply aju_top rp (orr_price rep) cut
    · exact (mul_le_mul_of_nonneg_left (ecp_coarse size.le below) rp.le).trans upper
    refine (mul_le_mul_of_nonneg_left ?_ rp.le).trans upper
    cases k with
    | zero =>
      rw [pow_zero, mul_one, Nat.sub_zero]
      exact ecp_coarse size.le below
    | succ l =>
      have many : l < (P.filter fun q => 2^24 ≤ q).card := roots.trans (card_le_card
        fun q qm => mem_filter.mpr ⟨inc qm, (tall q qm).le⟩)
      exact (kdn_floor size.le below many).2

#print axioms aju_scale
#print axioms aju_top
#print axioms aju_interval

end FiveSeedForest
