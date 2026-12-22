import Critical.TangentColumnProbe
import Critical.JointCellEntries
import Critical.ContactEighthState

/-! A low-frequency ordinary Fourier column from the spatial kernel price,
with attenuation on both incident legs. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open RealAxis.HeatSymbol
open Tangent Tangent.Cubic.Warm Tangent.Even
open scoped FixedMass NNReal InnerProductSpace
local instance tangentColumnKernelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a b : Contact Z δ) (z : Z)
local notation "I" => Grid 4
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "ν₀" => (volume : Measure UnitTorus)
open Alarm.OffBall.Source
variable {μ : Measure Z} [IsProbabilityMeasure μ] {B τ r : ℝ} {k : I}

private theorem row_averaging (X : Z → UnitTorus → ℝ)
    {w : UnitTorus → ℝ} (hc : Continuous w)
    (hp : ∀ y, 0 < w y) (hB : 0 ≤ B)
    (hX : Measurable (Function.uncurry X))
    (h : ∀ y, Bound μ 2 (fun z => X z y) (w y*B)) :
    Bound μ 2 (fun z => ∫ y, X z y ∂ν₀) ((∫ y, w y ∂ν₀)*B) := by
  have hi := hc.integrable_of_hasCompactSupport (μ:=ν₀) (HasCompactSupport.of_compactSpace _)
  have he (y) : Arc.Moment μ 2 (fun z => X z y) (w y*B) :=
    ⟨(h y).mem.integrable_norm_pow (by decide),(h y).moment (by decide)⟩
  have hH := Arc.Moment.weighted (μ:=μ) ν₀ (by decide : 0 < (2:ℕ)) hB X hX
    w hc.measurable hi hp he
  exact Bound.of_moment (by decide)
    (mul_nonneg (integral_nonneg (fun _ => (hp _).le)) hB)
    (hX.stronglyMeasurable.integral_prod_right' (ν:=ν₀)).aestronglyMeasurable hH.1 hH.2

private theorem row_joint {T : Type} [TopologicalSpace T] [TopologicalSpace.MetrizableSpace T]
    [MeasurableSpace T] [SecondCountableTopology T] [OpensMeasurableSpace T]
    (X : Z → T → ℝ) (hc : ∀ z, Continuous (X z)) (hm : ∀ y, Measurable fun z => X z y) :
    Measurable (Function.uncurry X) := by
  have he : Measurable (fun u : T × Z => X u.2 u.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun y z => X z y) hc hm
  exact he.comp measurable_swap

private theorem row_fee (U : Z → UnitTorus → ℂ) (V : Z → ℂ)
    {w : UnitTorus → ℝ} (hc : Continuous w)
    (hp : ∀ y, 0 < w y) (hB : 0 ≤ B)
    (hU : ∀ z, Continuous (U z))
    (hV : ∀ y, Measurable (fun z => U z y))
    (h : ∀ y, Bound μ 2 (fun z => U z y) (w y*B))
    (hh : ∀ z, ‖V z‖ ≤ Real.exp 1 * (∫ y, ‖U z y‖ ∂ν₀)) :
    Capped μ 2 V (Real.exp 1 * ((∫ y, w y ∂ν₀)*B)) := by
  let X (z : Z) (y : UnitTorus) := ‖U z y‖
  have hX : Measurable (Function.uncurry X) :=
    row_joint X (fun z => (hU z).norm) (fun y => (hV y).norm)
  have hv : Bound μ 2 (fun z => ∫ y, X z y ∂ν₀) ((∫ y, w y ∂ν₀)*B) :=
    row_averaging X hc hp hB hX (μ:=μ) (fun y => (h y).norm)
  refine hv.capped.weighted (Real.exp_pos 1).le ?_
  filter_upwards with z
  exact (hh z).trans (mul_le_mul_of_nonneg_left
    (le_abs_self (∫ y, X z y ∂ν₀)) (Real.exp_pos 1).le)

theorem plane_kernel {V : Z → Op} (hm : ∀ f, Measurable fun z => V z f)
    (hτ : 0 < τ) (hr : 0 < r) (hk : τ*frequency k ≤ 1) (hB : 0 ≤ B)
    (h : ∀ p : UnitTorus × UnitTorus, Bound μ 2
      (fun z => physicalHeatSmoothedKernel hτ (V z) p) (Arc.weight r p.1 p.2*B))
    (x : UnitTorus) :
    Capped μ 2 (fun z => ⟪physicalHeatVector hτ x,V z (e k)⟫_ℂ)
      (Real.exp 1 * ((∫ y, Arc.weight r x y ∂ν₀)*B)) := by
  exact row_fee
    (fun z y => physicalHeatSmoothedKernel hτ (V z) (x,y))
    (fun z => ⟪physicalHeatVector hτ x,V z (e k)⟫_ℂ)
    (w := Arc.weight r x)
    (show Continuous (Arc.weight r x) from Arc.weight_comp hr (continuous_const (y := x)) continuous_id)
    (Arc.weight_pos hr x) hB
    (fun z => (continuous_physicalHeatSmoothedKernel hτ (V z)).comp
      ((continuous_const (y := x)).prodMk continuous_id))
    (Arc.meas_kernel hm hτ x) (fun y => h (x,y))
    (fun z => plane_probe hτ (V z) k hk x)

theorem plane_price :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Y : Type} [MeasurableSpace Y] {ν₀₁ : Measure Y} [IsProbabilityMeasure ν₀₁]
      {δ : ℝ} (a : Contact Y δ) {y B : ℝ}, a.S = radiusTime y → 0 ≤ B →
    (∀ p : UnitTorus × UnitTorus, Bound ν₀₁ 2
      (fun z => physicalHeatSmoothedKernel
        (show 0 < radiusTime y/32 by have := Alarm.Mass.pos y; positivity)
        (a.field z) p) (Arc.weight (Real.exp y) p.1 p.2*(B/(Real.exp y)^6))) →
      ∀ k : I, a.S*a.a.ω k ≤ 1 →
      Capped ν₀₁ 2 (fun z => wash y (planeColumnResidual a z k)) (a.S*(C*B)) := by
  obtain ⟨C,hC,h⟩ := exists_integral_physicalNonlinearWeight_le
  refine ⟨Real.exp 1*(C+1),by positivity,?_⟩
  intro Y _ ν₀₁ _ δ a y B ha hb hu k hk
  let r := Real.exp y
  have hr : 0 < r := Real.exp_pos _
  letI : Fact (0 < 1/r) := ⟨by positivity⟩
  have hτ : 0 < radiusTime y/32 := by have := Alarm.Mass.pos y; positivity
  have hl : radiusTime y/32 * frequency k ≤ 1 := by
    rw [← ha]
    have hx : 1+frequency k ≤ 2*a.a.ω k := a.a.lower k
    linarith only [mul_le_mul_of_nonneg_left hx a.positive.le,a.positive,hk]
  have hx (x : UnitTorus) : Capped ν₀₁ 2 (fun z =>
      ⟪physicalHeatVector hτ x,a.field z (e k)⟫_ℂ) (Real.exp 1*((C+1)*r^4*(B/r^6))) := by
    refine (plane_kernel a.field_meas hτ hr hl (by positivity) hu x).mono ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((h hr x).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (by positivity))) (by positivity)) (Real.exp_pos _).le
  have hh := plane_heat_bound hτ (a.field_meas (e k)).aestronglyMeasurable hx
  refine (hh.capped.weighted (sq_nonneg a.S)
    (.of_forall fun z => wash_as_field a z y k)).mono (le_of_eq ?_)
  rw [show a.S = r^2 from ha]
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
