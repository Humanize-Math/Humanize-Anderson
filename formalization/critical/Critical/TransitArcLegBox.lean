import Critical.TransitArcLegKernel
import Critical.TransitArcLegFourth

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegBoxSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegBoxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegBoxProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Q : Ω → Op}
local notation "μ₀" => (P : Measure Ω)

theorem kernelBox_volume (hw : 0 < w) (x y : UnitTorus) :
    (kernelBox x y w).real univ ≤ ((4*w)^4)^2 := by
  have hh (z : UnitTorus) : (ν₁).real (testing w z) ≤ (4*w)^4 := by
    refine (measureReal_mono (Metric.closedBall_subset_ball (by linarith : w < 2*w))).trans ?_
    exact (ball_upper z (by positivity : 0 < 2*w)).trans_eq (by ring)
  rw [kernelBox,Measure.real,← univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,Measure.restrict_apply_univ,
    Measure.restrict_apply_univ,sq]
  exact mul_le_mul (hh _) (hh _) measureReal_nonneg (by positivity)

def KernelMoments (P : ProbabilityMeasure Ω) (hr : 0 < r) (Q : Ω → Op)
    (x y : UnitTorus) (w : ℝ) (n : ℕ) (A : ℝ) : Prop :=
  Measurable (fun z : (UnitTorus × UnitTorus) × Ω => physicalHeatSmoothedKernel hr (Q z.2) z.1) ∧
    ∀ᵐ p ∂kernelBox x y w, Bound (P : Measure Ω) n (fun z => physicalHeatSmoothedKernel hr (Q z) p) A

variable {hr : 0 < r}

theorem KernelMoments.energy (h : KernelMoments P hr Q x y w 2 A) (hw : 0 < w)
    (ha : 0 ≤ A) : Energy P (fun z => Real.sqrt (kernelPower x y w hr (Q z))) ((4*w)^4*A) :=
  slice_energy (F:=fun p z => physicalHeatSmoothedKernel hr (Q z) p) h.1 ha
    (by positivity) (kernelBox_volume hw x y) h.2

theorem KernelMoments.fourth (h : KernelMoments P hr Q x y w 4 A) (hw : 0 < w)
    (ha : 0 ≤ A) : Bound μ₀ 4 (fun z => Real.sqrt (kernelPower x y w hr (Q z))) ((4*w)^4*A) :=
  slice_fourth (F:=fun p z => physicalHeatSmoothedKernel hr (Q z) p) h.1 ha
    (by positivity) (kernelBox_volume hw x y) h.2 (fun z =>
      ((continuous_physicalHeatSmoothedKernel hr (Q z)).norm.pow 4).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

end Critical.LinearFlow.Meter
