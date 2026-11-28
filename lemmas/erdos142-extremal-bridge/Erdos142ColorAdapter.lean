import Erdos142ExtremalBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! User @xlh1551 assembled the checked adapter. The finite pigeonhole proof
is by @futurum-dev (#36820), and the exponential estimate by @ppleskov
(#36958). Their proof bodies are preserved. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2
open Filter
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∀ c : ℕ → Fin ((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a


end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2

/-!
# Monochromatic progressions from the quantitative density bound

The target is the van der Waerden statement with (ceil(log N) + 1)^4 colours for every
progression length at least four. It is reduced to two statements.

H1 is the quantitative density bound for sets without long progressions, in the form proved
formally in OpenAI, Quasipolynomial Bounds for Arithmetic Progressions (2026). It is word for
word the hypothesis H1 of reduction R1 of the step lower.R2.H1.R1.H2 (pull request 29901), so a
single proof of that bound closes both branches.

H2 is elementary real analysis: the saving exp(-c (log log N)^(1+eta)) eventually beats the
number of colours.

The theorem main is the pigeonhole principle over the colour classes: each class in [1,N]
has no progression, the classes partition [1,N], and their number times the density bound is
eventually less than N.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1

open Filter

/-- Sets in [1,N] without k-term progressions of positive step have density at most
C exp(-c (log log N)^(1+eta)), for every length at least four. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ (N : ℕ) (S : Finset ℕ), 3 ≤ N → S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (S.card : ℝ) ≤ C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))

/-- The saving eventually beats the fourth power of the logarithm. -/
def H2 : Prop :=
  ∀ C c η : ℝ, 0 < C → 0 < c → 0 < η → ∀ᶠ N : ℕ in atTop,
    C * (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) *
      Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ (1 + η)) < 1

/-- Pigeonhole: if every progression-free subset of [1,N] has at most B elements and
m * B < N, then every colouring with m colours has a monochromatic progression in [1,N]. -/
lemma mono_of_card_bound {k N m : ℕ} {B : ℝ} (hk : 1 ≤ k)
    (hB : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) → (S.card : ℝ) ≤ B)
    (hm : (m : ℝ) * B < N) (c : ℕ → Fin m) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a := by
  by_contra hno
  have hcls : ∀ t : Fin m, (((Finset.Icc 1 N).filter (fun x => c x = t)).card : ℝ) ≤ B := by
    intro t
    refine hB _ (Finset.filter_subset _ _) ?_
    rintro ⟨a, d, hd, h⟩
    refine hno ⟨a, d, hd, fun i hi => ?_⟩
    have h0 := h 0 (by omega)
    have hi' := h i hi
    simp only [Finset.mem_filter, zero_mul, add_zero] at h0 hi'
    exact ⟨hi'.1, hi'.2.trans h0.2.symm⟩
  have hsum : ((Finset.Icc 1 N).card : ℝ) =
      ∑ t : Fin m, (((Finset.Icc 1 N).filter (fun x => c x = t)).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.Icc 1 N) (t := Finset.univ)
      (f := c) (fun x _ => Finset.mem_univ _)
    exact_mod_cast this
  have hle : ((Finset.Icc 1 N).card : ℝ) ≤ (m : ℝ) * B := by
    rw [hsum]
    calc ∑ t : Fin m, (((Finset.Icc 1 N).filter (fun x => c x = t)).card : ℝ)
        ≤ ∑ _t : Fin m, B := Finset.sum_le_sum (fun t _ => hcls t)
      _ = (m : ℝ) * B := by simp
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2.H1 := by
  intro h1 h2 k hk
  obtain ⟨C, c, η, hC, hc, hη, hb⟩ := h1 k hk
  filter_upwards [h2 C c η hC hc hη, eventually_ge_atTop 3] with N hN hN3 col
  refine mono_of_card_bound (by omega) (fun S hS hfree => hb N S hN3 hS hfree) ?_ col
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have := mul_lt_mul_of_pos_right hN hNpos
  nlinarith [this]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1

/-! With x = log log N, (ceil (log N) + 1)^4 is at most 16 e^(4x), and x (c x^eta - 4) tends to infinity,
so C (ceil (log N) + 1)^4 exp(-c x^(1+eta)) is eventually below 1. -/

open Filter Real Topology

namespace OMA.E142Poly

theorem key (C c η : ℝ) (hC : 0 < C) (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, C * (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) *
      Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ (1 + η)) < 1 := by
  have hx : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hg : Tendsto (fun x : ℝ => x * (c * x ^ η + (-4))) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-4) ((tendsto_rpow_atTop hη).const_mul_atTop hc))
  have hE : Tendsto (fun x : ℝ => Real.exp (-(x * (c * x ^ η + (-4))))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hg
  have hev := (hE.comp hx).eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / (16 * C) by positivity))
  filter_upwards [hev, eventually_ge_atTop 8, hx.eventually (eventually_gt_atTop 0)] with N hN hN8 hxpos
  simp only [Function.comp] at hN
  set L := Real.log (N : ℝ) with hLdef
  set x := Real.log L with hxdef
  have he2 : Real.exp 2 < 8 := by
    have h1 := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  have hL2 : 2 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    exact he2.le.trans (by exact_mod_cast hN8)
  have hLpos : 0 < L := by linarith
  have hceil : ((⌈L⌉₊ : ℝ) + 1) ≤ 2 * L := by
    have := Nat.ceil_lt_add_one hLpos.le; linarith
  have hcast : (((⌈L⌉₊ + 1) ^ 4 : ℕ) : ℝ) = ((⌈L⌉₊ : ℝ) + 1) ^ 4 := by push_cast; ring
  have hpow4 : ((⌈L⌉₊ : ℝ) + 1) ^ 4 ≤ 16 * Real.exp (4 * x) := by
    have hLx : L = Real.exp x := (Real.exp_log hLpos).symm
    calc ((⌈L⌉₊ : ℝ) + 1) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by positivity) hceil 4
      _ = 16 * L ^ 4 := by ring
      _ = 16 * Real.exp (4 * x) := by rw [hLx, ← Real.exp_nat_mul]; norm_num
  have hsplit : x ^ (1 + η) = x * x ^ η := by
    rw [Real.rpow_add hxpos, Real.rpow_one]
  have hexp : Real.exp (4 * x) * Real.exp (-c * x ^ (1 + η)) = Real.exp (-(x * (c * x ^ η + (-4)))) := by
    rw [← Real.exp_add, hsplit]; congr 1; ring
  rw [hcast]
  calc C * ((⌈L⌉₊ : ℝ) + 1) ^ 4 * Real.exp (-c * x ^ (1 + η))
      ≤ C * (16 * Real.exp (4 * x)) * Real.exp (-c * x ^ (1 + η)) := by
        gcongr
    _ = 16 * C * Real.exp (-(x * (c * x ^ η + (-4)))) := by rw [← hexp]; ring
    _ < 16 * C * (1 / (16 * C)) := by gcongr
    _ = 1 := by field_simp

end OMA.E142Poly


theorem Erdos142ExtremalBridge.coloring_of_quantitative_density
    (h : OAI.Erdos3.QuantitativeDensityTheorem) : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1.main (Erdos142ExtremalBridge.density_transfer h) OMA.E142Poly.key

#print axioms Erdos142ExtremalBridge.coloring_of_quantitative_density
