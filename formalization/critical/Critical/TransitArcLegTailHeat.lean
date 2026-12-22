import Critical.TransitArcLegGaussian
import FixedMass.PhysicalMarkedInitialProjection
import FixedMass.QuadraticTightnessNoiseHeat

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcTailHeatSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcTailHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcTailHeatProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Q : Ω → Op}
local notation "μ₀" => (P : Measure Ω)


theorem slice_estimate (hw : 0 < w) (ha : 0 ≤ A) (b : Seed.Cover w) (i : Fin b.n)
    (hu : ∀ᵐ z ∂ν₁, dist z (b.center i) ≤ w → ‖u z‖ ≤ A) :
    ‖slice b i u‖ ≤ (4*w)^2*A := by
  refine (slice_ball b i u).trans (le_of_sq_le_sq ?_ (by positivity))
  let S := testing w (b.center i)
  have he : (ν₁).real S ≤ (4*w)^4 := by
    refine (measureReal_mono (Metric.closedBall_subset_ball (by linarith : w < 2*w))).trans ?_
    exact (ball_upper _ (by positivity : 0 < 2*w)).trans_eq (by ring)
  have hi := ((Lp.memLp u).integrable_norm_pow (p:=2) (by decide)).integrableOn (s:=S)
  rw [ballNorm,restrictedTorusL2_norm_sq]
  refine le_trans (integral_mono_ae hi (integrable_const (A^2)) ?_) ?_
  · filter_upwards [ae_restrict_of_ae (s:=S) hu,ae_restrict_mem
      (show MeasurableSet S from measurableSet_closedBall)] with z hz ht
    exact pow_le_pow_left₀ (norm_nonneg _) (hz ht) 2
  rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)

theorem slice_heat :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ (hr : 0 < w^2/512)
      (b : Seed.Cover w) (i : Fin b.n) (x : UnitTorus),
      ‖slice b i (physicalHeatVector hr x)‖ ≤
        B/w^2 * Real.exp (-(1:ℝ)*(dist x (b.center i)/w)) := by
  obtain ⟨C,hc,h⟩ := gaussian_flat
  refine ⟨16*C,by positivity,?_⟩
  intro w hw hu hr b i x
  have hh : ‖slice b i (physicalHeatVector hr x)‖ ≤
      (4*w)^2*(C/w^4*Real.exp (-(1:ℝ)*(dist x (b.center i)/w))) := by
    refine slice_estimate hw (by positivity) b i ?_
    filter_upwards [eventuallyEq_physicalHeatVector hr x] with z hz h₀
    rw [hz,torusHeatKernel]
    exact h hw hu x z (by simpa using hw.le) h₀
  refine hh.trans_eq ?_
  field_simp
  ring

end Critical.LinearFlow.Meter
