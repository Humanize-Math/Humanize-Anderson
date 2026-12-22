import Critical.TransitArcLegTiltAverage

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 180000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcLegTiltTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegTiltTransferSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}


omit [IsProbabilityMeasure μ] in
theorem leg_tilt_product {U : Ω → ℂ} {s d : ℝ} {a : ℂ}
    (h : Bound μ 4 U d) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (hl : ‖a‖ ≤ B*s*s) (hu : s*d ≤ A) :
    Bound μ 4 (fun v => a * U v) (s*(B*A)) := by
  refine (h.weighted (norm_nonneg a) (aestronglyMeasurable_const.mul h.measured)
    (.of_forall fun v => (norm_mul a (U v)).le)).mono ?_
  refine (mul_le_mul_of_nonneg_right hl h.pos).trans ?_
  rw [mul_assoc (B*s),mul_comm B s]
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg hs hb)).trans_eq (mul_assoc _ _ _)

theorem convolution_bound (hr : 0 < r) (hq : StronglyMeasurable Q)
    (hf : Summable f) (hw : 0 < w) (hc : edgeBound γ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : ∀ z, ‖legWaves f (x-z)‖ ≤ B/w^6*edge γ w x z*edge γ w x z)
    (h : ∀ z, ∃ d : ℝ, Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (Q v) (z,y)) d ∧
        edge γ w x z * d ≤ A) :
    Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (harmonics f * Q v) (x,y))
      (C*B/w^2*A) := by
  let F (v : Ω) (z : UnitTorus) := legWaves f (x-z)*physicalHeatSmoothedKernel hr (Q v) (z,y)
  have hx : Continuous (fun z : UnitTorus => (x,z)) := continuous_const.prodMk continuous_id
  have he := (legWaves_continuous hf).comp hx
  simp only [Function.comp_def] at he
  have hm : Measurable (Function.uncurry F) := by
    have h₁ : Measurable (fun u : Ω × UnitTorus => ((u.2,y),u.1)) :=
      (measurable_snd.prodMk measurable_const).prodMk measurable_fst
    have h₂ : Measurable (fun u : Ω × UnitTorus => u.2) := measurable_snd
    have h₃ := (he.measurable.comp h₂).mul ((kernel_joint hq hr).comp h₁)
    simpa only [Function.comp_def,Function.uncurry,F] using h₃
  have hs (z : UnitTorus) : Bound μ 4 (fun v => F v z) (edge γ w x z*(B/w^6*A)) := by
    obtain ⟨d,hd,hu⟩ := h z
    have hu' : 0 ≤ edge γ w x z := (Real.exp_pos _).le
    exact leg_tilt_product (a:=legWaves f (x-z)) (B:=B/w^6) hd hu' (div_nonneg hb (by positivity)) (hl z) hu
  have h₀ := leg_average hm hs (by positivity) hw hc
  simp_rw [legWaves_convolution hf hr]
  exact h₀.mono (le_of_eq (by field_simp; ring))

end Critical.LinearFlow.Meter
