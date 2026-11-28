import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-!
# Complete trajectories of a vector field on a compact manifold

A C¹ vector field on a compact boundaryless Hausdorff manifold modeled on a Banach space has a
global integral curve through each point. Its trajectories obey the additive time law.
This auxiliary result addresses the continuation step in project note #120917 on the
one-dimensional smooth Poincaré problem. It applies in any model dimension.
Proof assembled by xlh1551. The local derivative calculation retains its Mathlib attribution below.
-/

open Set Filter Topology

namespace OMA.SmoothSphereCases

/-- Any locally uniform, downward-closed lifetime bound can be chosen uniformly on a compact set. -/
theorem uniform_lifetime_of_compact {X T : Type*} [TopologicalSpace X] [LinearOrder T]
    {s : Set X} (hs : IsCompact s) {z : T} (habove : ∃ t, z < t)
    (P : X → T → Prop) (hshrink : ∀ x r t, t ≤ r → P x r → P x t)
    (hlocal : ∀ x ∈ s, ∃ r, z < r ∧ ∀ᶠ y in 𝓝[s] x, P y r) :
    ∃ r, z < r ∧ ∀ x ∈ s, P x r := by
  apply hs.induction_on (p := fun u => ∃ r, z < r ∧ ∀ y ∈ u, P y r)
  · obtain ⟨r, hr⟩ := habove
    exact ⟨r, hr, by simp⟩
  · rintro u v huv ⟨r, hr, hv⟩
    exact ⟨r, hr, fun x hx => hv x (huv hx)⟩
  · rintro u v ⟨r, hr, hu⟩ ⟨t, ht, hv⟩
    refine ⟨min r t, lt_min hr ht, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact hshrink x r _ (min_le_left _ _) (hu x hx)
    · exact hshrink x t _ (min_le_right _ _) (hv x hx)
  · intro x hx
    obtain ⟨r, hr, hneigh⟩ := hlocal x hx
    exact ⟨{y | P y r}, hneigh, r, hr, fun _ hy => hy⟩

end OMA.SmoothSphereCases

open Set Filter Metric Topology

namespace OMA.SmoothSphereCases

/-- Joint continuity shrinks the initial-point and time neighborhoods together, retaining an
interval of the same duration for every nearby start when the curve must stay in a chart. -/
theorem shrink_flow_into_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {c : E} {U : Set E} (hU : U ∈ 𝓝 c)
    {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (F : E × ℝ → E)
    (hF : ∀ x ∈ closedBall c r, F (x,0) = x ∧
      ∀ t ∈ Icc (0-d) (0+d), HasDerivWithinAt (fun t => F (x,t))
        (f (F (x,t))) (Icc (0-d) (0+d)) t)
    (hcont : ContinuousOn F (closedBall c r ×ˢ Icc (0-d) (0+d))) :
    ∃ e > (0 : ℝ), ∀ᶠ x in 𝓝 c, ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Ioo (-e) e, γ t ∈ U ∧ HasDerivAt γ (f (γ t)) t := by
  have hr' : 0 < r := hr
  have hB := closedBall_mem_nhds c hr'
  have hI : Icc (0 - d) (0 + d) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have hc : ContinuousAt F (c, 0) := hcont.continuousAt (prod_mem_nhds hB hI)
  have hcenter : F (c, 0) = c := (hF c (mem_closedBall_self hr'.le)).1
  have hpre : F ⁻¹' U ∈ 𝓝 (c, (0 : ℝ)) := hc (by simpa [hcenter] using hU)
  rw [nhds_prod_eq] at hpre
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨min b d, lt_min hb hd, ?_⟩
  filter_upwards [hS, hB] with x hx hxB
  refine ⟨fun t => F (x,t), (hF x hxB).1, ?_⟩
  intro t ht
  have hbt : t ∈ Ioo (-b) b := (Ioo_subset_Ioo (neg_le_neg (min_le_left b d)) (min_le_left b d)) ht
  have hdt : t ∈ Ioo (0-d) (0+d) := by
    simpa using (Ioo_subset_Ioo (neg_le_neg (min_le_right b d)) (min_le_right b d) ht)
  have htT : t ∈ T := hball (by simpa [Real.ball_eq_Ioo] using hbt)
  exact ⟨hST ⟨hx, htT⟩, ((hF x hxB).2 t (Ioo_subset_Icc_self hdt)).hasDerivAt
    (Icc_mem_nhds hdt.1 hdt.2)⟩

end OMA.SmoothSphereCases

open Set Filter Metric Topology

namespace OMA.SmoothSphereCases

/-- A local Euclidean flow, with a common time interval for nearby starting points, whose
trajectories stay inside a prescribed neighborhood of the chart center. -/
theorem local_curves_in_neighborhood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {c : E} (hf : ContDiffAt ℝ 1 f c)
    {U : Set E} (hU : U ∈ 𝓝 c) :
    ∃ e > (0 : ℝ), ∀ᶠ x in 𝓝 c, ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Ioo (-e) e, γ t ∈ U ∧ HasDerivAt γ (f (γ t)) t := by
  obtain ⟨d, hd, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨F, hF, hcont⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  exact shrink_flow_into_chart hU hd hr F hF hcont

end OMA.SmoothSphereCases

open Set Filter Manifold Topology

namespace OMA.SmoothSphereCases

/-- Compactness and a uniform local flow for starts near each point give a global integral curve. -/
theorem global_curve_of_neighborhood_lifetimes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (h : ∀ x : M, ∃ e > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∃ γ : ℝ → M,
      γ 0 = y ∧ IsMIntegralCurveOn γ v (Ioo (-e) e)) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  let P (y : M) (e : ℝ) := ∃ γ, γ 0 = y ∧ IsMIntegralCurveOn γ v (Ioo (-e) e)
  have shrink : ∀ y r t, t ≤ r → P y r → P y t := by
    rintro y r t htr ⟨γ, hγ, hi⟩
    exact ⟨γ, hγ, hi.mono (Ioo_subset_Ioo (neg_le_neg htr) htr)⟩
  obtain ⟨e, he, hu⟩ := uniform_lifetime_of_compact (s := (univ : Set M)) isCompact_univ
    (z := (0 : ℝ)) ⟨1, zero_lt_one⟩ P shrink (by simpa [P] using h)
  exact exists_isMIntegralCurve_of_isMIntegralCurveOn hv he (fun y => hu y (mem_univ _)) x

end OMA.SmoothSphereCases

/-
The chart derivative calculation is adapted from Mathlib's
Geometry/Manifold/IntegralCurve/ExistUnique.lean.
Copyright (c) 2023 Winston Yin. Released under the Apache 2.0 license.
-/

open Function Set Filter Manifold Topology

namespace OMA.SmoothSphereCases

theorem local_manifold_flow_lifetime
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x} (x₀ : M)
    (hv : CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀) :
    ∃ e > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ∃ γ : ℝ → M, γ 0 = x ∧
      IsMIntegralCurveOn γ v (Ioo (-e) e) := by
  have hx : I.IsInteriorPoint x₀ := BoundarylessManifold.isInteriorPoint
  let V : E → E := fun z =>
    tangentCoordChange I ((extChartAt I x₀).symm z) x₀ ((extChartAt I x₀).symm z)
      (v ((extChartAt I x₀).symm z))
  rw [contMDiffAt_iff] at hv
  obtain ⟨_, hv⟩ := hv
  have hV : ContDiffAt ℝ 1 V (extChartAt I x₀ x₀) :=
    (hv.contDiffAt (range_mem_nhds_isInteriorPoint hx)).snd
  obtain ⟨e, he, hcurve⟩ := local_curves_in_neighborhood hV
    (isOpen_interior.mem_nhds ((I.isInteriorPoint_iff).mp hx))
  refine ⟨e, he, ?_⟩
  filter_upwards [(continuousAt_extChartAt (I := I) x₀).tendsto.eventually hcurve,
    extChartAt_source_mem_nhds (I := I) x₀] with x hxcurve hxs
  obtain ⟨f, hf0, hf⟩ := hxcurve
  let γ := (extChartAt I x₀).symm ∘ f
  refine ⟨γ, ?_, ?_⟩
  · exact (congrArg (extChartAt I x₀).symm hf0).trans ((extChartAt I x₀).left_inv hxs)
  intro t ht
  let xₜ : M := γ t
  obtain ⟨hf3, h⟩ := hf t ht
  have hf3' : f t ∈ (extChartAt I x₀).target := interior_subset hf3
  have hft1 := mem_preimage.mp <|
    mem_of_mem_of_subset hf3' (extChartAt I x₀).target_subset_preimage_source
  have hft2 := mem_extChartAt_source (I := I) xₜ
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨(continuousAt_extChartAt_symm'' hf3').comp h.continuousAt,
    @HasDerivWithinAt.hasFDerivWithinAt ℝ _ E _ _ _ _ _ _ (inferInstance : ContinuousSMul ℝ E) _ ?_⟩
  simp only [mfld_simps]
  change HasDerivWithinAt ((extChartAt I xₜ ∘ (extChartAt I x₀).symm) ∘ f) (v xₜ) univ t
  apply HasDerivAt.hasDerivWithinAt
  rw [← tangentCoordChange_self (I := I) (x := xₜ) (z := xₜ) (v := v xₜ) hft2,
    ← tangentCoordChange_comp (I := I) (w := xₜ) (x := x₀) (y := xₜ) (z := xₜ) (v := v xₜ) ⟨⟨hft2, hft1⟩, hft2⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ h
  apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
    mem_nhds_iff.mpr ⟨interior (extChartAt I x₀).target,
      subset_trans interior_subset (extChartAt_target_subset_range ..), isOpen_interior, hf3⟩
  rw [← (extChartAt I x₀).right_inv hf3']
  exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩

/-- Every C¹ vector field on a compact boundaryless Hausdorff manifold modeled on a Banach space
has a complete integral curve through each point. -/
theorem global_curve_of_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
  global_curve_of_neighborhood_lifetimes hv (fun y => local_manifold_flow_lifetime y hv.contMDiffAt) x


/-- The complete trajectories obey the time-addition law. The law follows by uniqueness
applied to a translated trajectory and the one starting at its translated origin. -/
theorem exists_global_orbit_of_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ∃ Φ : ℝ → M → M, (∀ x, Φ 0 x = x) ∧
      (∀ t s x, Φ (t + s) x = Φ t (Φ s x)) ∧ (∀ x, IsMIntegralCurve (fun t => Φ t x) v) := by
  choose γ hzero hcurve using global_curve_of_compact hv
  refine ⟨fun t x => γ x t, hzero, ?_, hcurve⟩
  intro t s x
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv
    ((hcurve x).comp_add s) (hcurve (γ x s)) (by simp [Function.comp_apply, hzero])
  exact congrFun heq t

end OMA.SmoothSphereCases
