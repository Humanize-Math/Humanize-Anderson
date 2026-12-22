import Critical.FastCurveWeak
import Critical.FastEnvelope

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastcurveweakFastEnvelopeSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open scoped NNReal
local instance fastCurveMarkOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : ℝ → Ω → Op} {L : ℝ≥0} {r : ℝ}

namespace Tight

structure Estimates (R : ℝ → Ω → Op) (L : ℝ≥0) : Prop where
  meas : ∀ s ∈ Icc (0:ℝ) 1, Measurable (R s)
  lip : ∀ z, LipschitzOnWith L (fun s => R s z) (Icc 0 1)
  symm : ∀ s ∈ Icc (0:ℝ) 1, ∀ z, Symmetric (R s z)
  compact : ∀ r ∈ Ioo (0:ℝ) 1, ∀ z, ∃ K : Set E₀, IsCompact K ∧
    ∀ᶠ u in 𝓝[≠] r, ∀ v : E₀, ‖v‖ = 1 → slope (fun s => R s z) r u v ∈ K

def jet (R : ℝ → Ω → Op) (r : ℝ) :=
  (points R r).indicator (fun z => deriv (fun s => R s z) r)

namespace Estimates
variable (h : Estimates R L) (hr : r ∈ Ioo (0:ℝ) 1)
include h hr

theorem slope_symm (z : Ω) : ∀ᶠ u in 𝓝[≠] r, Symmetric (slope (fun s => R s z) r u) := by
  have he : ∀ᶠ u in 𝓝[≠] r, u ∈ Icc (0:ℝ) 1 :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  filter_upwards [he] with u hu
  intro f g
  simp only [slope_def_module,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ← Complex.coe_smul,inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,
    Complex.conj_ofReal,h.symm u hu z _ _,h.symm r (Ioo_subset_Icc_self hr) z _ _]

theorem deriv_point (hz : z ∈ points R r) : HasDerivAt (fun s => R s z) (jet R r z) r := by
  rw [jet,indicator_of_mem hz]
  obtain ⟨K,hK,he⟩ := h.compact r hr z
  exact (differentiable hK ((h.slope_symm hr z).and he) (at_point hz)).hasDerivAt

theorem symmetric (z : Ω) : Symmetric (jet R r z) := by
  by_cases hz : z ∈ points R r
  · intro f g
    have hh := hasDerivAt_iff_tendsto_slope.mp (h.deriv_point hr hz)
    have h₁ := (show Continuous (fun T : Op => ⟪T f,g⟫_ℂ) by fun_prop).continuousAt.tendsto.comp hh
    have h₂ := (show Continuous (fun T : Op => ⟪f,T g⟫_ℂ) by fun_prop).continuousAt.tendsto.comp hh
    exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ((h.slope_symm hr z).mono fun u hu => hu f g)
  intro f g
  simp [jet,hz]

theorem measurable (f : E₀) : Measurable (fun z => jet R r z f) := by
  let G (u : ℝ) (z : Ω) := slope (fun s => R s z f) r u
  let F (u : ℝ) := if u ∈ Icc (0:ℝ) 1 then (points R r).indicator (G u) else 0
  refine measurable_of_tendsto_metrizable' (f := F) (𝓝[≠] r) ?_ (tendsto_pi_nhds.mpr ?_)
  · intro u
    by_cases hu : u ∈ Icc (0:ℝ) 1
    · simp only [F,if_pos hu]
      refine Measurable.indicator ?_ (points_meas h.meas h.lip hr)
      simp only [G,slope_def_module]
      exact measurable_const.smul (((ContinuousLinearMap.apply ℂ E₀ f).measurable.comp
        (h.meas _ hu)).sub (((ContinuousLinearMap.apply ℂ E₀ f).measurable.comp
        (h.meas _ (Ioo_subset_Icc_self hr)))))
    simp only [F,if_neg hu]
    exact measurable_const
  intro z
  have he : ∀ᶠ u in 𝓝[≠] r, u ∈ Icc (0:ℝ) 1 :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  by_cases hz : z ∈ points R r
  · have hh := hasDerivAt_iff_tendsto_slope.mp
      (((ContinuousLinearMap.apply ℂ E₀ f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
        (h.deriv_point hr hz))
    refine hh.congr' ?_
    filter_upwards [he] with u hu
    simp only [F,if_pos hu,indicator_of_mem hz]
    rfl
  simp only [jet,indicator_of_not_mem hz,ContinuousLinearMap.zero_apply]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with u hu
  simp only [F,if_pos hu,indicator_of_not_mem hz]

theorem mark : Mark (jet R r) := by
  refine ⟨h.symmetric hr,h.measurable hr,L,L.coe_nonneg,fun z => ?_⟩
  by_cases hz : z ∈ points R r
  · exact (h.deriv_point hr hz).le_of_lipschitzOn (Icc_mem_nhds hr.1 hr.2) (h.lip z)
  simp [jet,hz]

omit hr in
theorem almost : ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → ∀ᵐ z ∂μ,
    HasDerivAt (fun s => R s z) (jet R r z) r := by
  filter_upwards [ae_points (μ := μ) h.meas h.lip] with s hs h₀
  exact (hs h₀).mono fun _ hz => h.deriv_point h₀ hz

end Estimates
end Tight
end Critical.LinearFlow.Meter

