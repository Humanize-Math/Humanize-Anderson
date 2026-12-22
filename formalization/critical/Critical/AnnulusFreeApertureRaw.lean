import Critical.AnnulusFreeGlobal

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance whirlApertureRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlApertureRawVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)


def globalEntry (u : α × α) : K →L[ℂ] ℂ :=
  let H := physicalHeatVector (L:=1) (show 0 < v.old/16 by linarith only [v.active])
  (innerSL ℂ (H u.1)).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 (H u.2))

theorem globalEntry_cont : Continuous v.globalEntry := by
  let ht : 0 < v.old/16 := by linarith only [v.active]
  have h := continuous_physicalHeatVector (L:=1) ht
  exact ((innerSL ℂ).continuous.comp (h.comp continuous_fst)).clm_comp
    ((ContinuousLinearMap.apply ℂ UnitTorusL2 : UnitTorusL2 →L[ℂ] (K →L[ℂ] UnitTorusL2)).continuous.comp
      (h.comp continuous_snd))

def rawForm (x : UnitTorus) (i : Cell n) : K →L[ℝ] ℝ :=
  (scale n)⁻¹ • Complex.reCLM.comp ((∫ u in (fun p : α × α => p.1) ⁻¹'
    ball (tile x i) (1/(n:ℝ)/2), v.globalEntry u ∂π₀).restrictScalars ℝ)

private theorem full_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : α × α → V →L[ℂ] ℂ} (h : Continuous f) {S : Set (α × α)}
    (hs : MeasurableSet S) (T : V) :
    ((∫ u in S, f u ∂π₀) T).re = ∫ u, S.indicator (fun p => (f p T).re) u ∂π₀ := by
  have hi := h.integrable_of_hasCompactSupport
    (μ:=π₀) (HasCompactSupport.of_compactSpace _)
  have he := (h.clm_apply (continuous_const (y:=T))).integrable_of_hasCompactSupport
    (μ:=π₀) (HasCompactSupport.of_compactSpace _)
  rw [ContinuousLinearMap.integral_apply hi.integrableOn,
    integral_indicator hs]
  exact (integral_re he.integrableOn).symm

theorem rawForm_apply (x : UnitTorus) (i : Cell n) (T : K) :
    v.rawForm x i T = v.raw x T i := by
  exact congrArg (fun z : ℝ => (scale n)⁻¹*z) (full_apply (V:=K) v.globalEntry_cont
    (measurableSet_ball.preimage measurable_fst :
      MeasurableSet ((fun p : α × α => p.1) ⁻¹' ball (tile x i) (1/(n:ℝ)/2))) T)

end Critical.Tangent.FreeSum.View
