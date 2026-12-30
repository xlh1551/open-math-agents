import Ziziphus53Search

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

variable {n j u v L R k H C : ℕ} {S Y F : Finset ℕ} {r : ℚ}

/-- Transfer to the reduced fraction expected by Olive and later
continuations. A higher initial reserve changes only the root test. -/
theorem zzp_transfer (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (high : 2^C < ∏ p ∈ S, (crdPower n p+1)) (cut : 58000 ≤ R)
    (cap : (nrxU false tmxH50.1 / arnRatio trfBase).den * R^(37-k) ≤ 2^H)
    (small : k ≤ 27) (fit : (H+5)*2^k ≤ C) (finish : NglFinish)
    (test : zzpRoot (olvWrap false tmxH50.1 finish) (k+1) R = true) :
    olvReached finish false n S 58000 := by
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have many := znn_reserve D large cost at60 high (lt_of_lt_of_le (by decide) cut) cap small fit
  obtain ⟨j,x,y,J,r,price,tail,pass⟩ := zzp_reached D large cost at60 cut many test
  rw [←at60] at tail
  have rp : 0 < r := by
    rw [tail.2.1]
    exact (kdn_positive D false).trans (kdn_interval D large ha hb tail.1).1
  have target : gerRep (nmxNum false tmxH50.1) (nmxDen false tmxH50.1) (kdnU n S false) := by
    rw [tgn_target D large cost at60]
    exact nmx_target false tmxH50.1
  exact ⟨j,_,_,J,r,olv_start target price rp,tail,pass⟩

/-- Recompute the cutoff after reducing the residual fraction. This
estimate applies to any later state, with the full budget restored. -/
theorem zzp_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : false = true ↔ n.factorization 11 = 2)
    (hb : false = true ↔ ¬4 ∣ n.factorization 11)
    (high : 2^C < ∏ p ∈ S, (crdPower n p+1))
    (tail : nerTail false (kdnM n S) (kdnOutside n S false) Y L j r F)
    (rep : gerRep v u (kdnU n S false / r))
    (rp : 0 < R) (cap : u * R^(j-k) ≤ 2^H) (small : k ≤ 27) (fit : (H+5)*2^k ≤ C) :
    k < j ∧ nrxPart L^(j-(k+1)) * nrxPart R^(k+1) ≤ kdnU n S false / r * (1+1/2^500) := by
  obtain ⟨sub, ratio, _, budget, lo⟩ := tail
  subst r
  have den := kdn_fraction rep.1 rep.2.symm
  have count : (kdnOutside n S false \ Y).card ≤ j := by
    have paid := kdn_budget D hb sub
    omega
  have many := znn_large D large shape ha hb sub high count rp
    ((Nat.mul_le_mul_right _ den).trans cap) small fit
  obtain ⟨more, floor⟩ := kdn_floor count lo many
  obtain ⟨strict, upper⟩ := kdn_interval D large ha hb sub
  have pos := (kdn_positive D false).trans strict
  refine ⟨more, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_comm]
  exact (mul_le_mul_of_nonneg_left floor pos.le).trans upper

theorem zzp_tier (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : false = true ↔ n.factorization 11 = 2)
    (hb : false = true ↔ ¬4 ∣ n.factorization 11)
    (high : 2^C < ∏ p ∈ S, (crdPower n p+1))
    (tail : nerTail false (kdnM n S) (kdnOutside n S false) Y L j r F)
    (rep : gerRep v u (kdnU n S false / r))
    (small : k ≤ 27) (fit : (H+5)*2^k ≤ C) :
    olvTier L j u v k H = false := by
  cases eq : olvTier L j u v k H with
  | false => rfl
  | true =>
    simp only [olvTier, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at eq
    obtain ⟨more, upper⟩ := zzp_bound D large shape ha hb high tail rep
      (olv_radius j u k H) eq.1 small fit
    rcases eq.2 with bad | ⟨⟨⟨_,room⟩,radius⟩,test⟩
    · exact (more.not_ge bad).elim
    rw [olv_compare rep room radius upper] at test
    exact (Bool.false_ne_true test).elim

#print axioms zzp_transfer
#print axioms zzp_bound
#print axioms zzp_tier

end FiveSeedForest
