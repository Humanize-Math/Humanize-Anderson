import Critical.TransitArcLegProduct
import Critical.JointOffTriple

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegOuterSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegOuterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegOuterProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}


variable {f : Grid 4 → ℝ} {a : Coordinates.Kinetic}


open Shield.Alarm.OffBall.Source
variable {γ α β : ℝ} {U V : Op}

theorem screen_left_entry (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hr : 0 < t/512) (U V : Op)
    (x y : UnitTorus) :
    physicalHeatSmoothedKernel hr (U*screen t a*V) (x,y) =
      ∫ z, physicalHeatSmoothedKernel hr (U*harmonics (stripValue t a)) (x,z) *
        physicalHeatSmoothedKernel hr V (z,y) := by
  rw [(stripValue_factor ht ha hr).2,← mul_assoc U,leg_heat_product]

theorem screen_right_entry (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hr : 0 < t/512) (U V : Op)
    (x y : UnitTorus) :
    physicalHeatSmoothedKernel hr (U*screen t a*V) (x,y) =
      ∫ z, physicalHeatSmoothedKernel hr U (x,z) *
        physicalHeatSmoothedKernel hr (harmonics (stripValue t a)*V) (z,y) := by
  rw [(stripValue_factor ht ha hr).1,← mul_assoc U,mul_assoc (U*_),
    leg_heat_product]

theorem leg_outer_flip (hr : 0 < r) (V : Op) (hf : Summable f) (x y : UnitTorus) :
    ‖physicalHeatSmoothedKernel hr (V*harmonics f) (x,y)‖ =
      ‖physicalHeatSmoothedKernel hr (harmonics f*V.adjoint) (y,x)‖ := by
  simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.mul_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left,← harmonics_symm hf,norm_inner_symm]

theorem leg_outer_integral (hr : 0 < r) (V : Op) (hf : Summable f)
    (h : ∀ z, ‖legWaves f (x-z)‖ * ‖physicalHeatSmoothedKernel hr V (z,y)‖ ≤
      edge γ w x z*A) (ha : 0 ≤ A) (hw : 0 < w) (hc : edgeBound γ C) :
    ‖physicalHeatSmoothedKernel hr (harmonics f * V) (x,y)‖ ≤ C*w^4*A := by
  rw [legWaves_convolution hf hr]
  have h₁ : Continuous (fun z : UnitTorus => (x,z)) := continuous_const.prodMk continuous_id
  have h₂ : Continuous (fun z : UnitTorus => (z,y)) := continuous_id.prodMk continuous_const
  have h₃ := ((legWaves_continuous hf).comp h₁).mul
    ((continuous_physicalHeatSmoothedKernel hr V).comp h₂)
  simp only [Function.comp_def] at h₃
  have h₄ : Continuous (edge γ w x) := by unfold Shield.Alarm.OffBall.Source.edge; fun_prop
  have hi := h₃.norm.integrable_of_hasCompactSupport (μ:=ν₁) (HasCompactSupport.of_compactSpace _)
  have h₅ : Continuous (fun z => edge γ w x z*A) := h₄.mul continuous_const
  have hj := h₅.integrable_of_hasCompactSupport (μ:=ν₁)
    (HasCompactSupport.of_compactSpace _)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hi hj ?_).trans ?_)
  · intro z
    simpa only [norm_mul] using h z
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hc hw x) ha

end Critical.LinearFlow.Meter
