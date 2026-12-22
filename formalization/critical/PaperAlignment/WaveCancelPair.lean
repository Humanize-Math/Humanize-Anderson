import PaperAlignment.WaveCancelEnergy
import PaperAlignment.WaveCancelBound

/-! Quadratic gain for a local spatial kernel testing the
change in the constant mode. All random operators use the same sample. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelPairTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


local instance waveCancelPairTopology : TopologicalSpace.SeparableSpace (PhysicalTorusL2 1) := separableSpace_unitTorusL2
variable {μ : Measure (Space Ω)} [IsProbabilityMeasure μ] {n : ℕ}

theorem cancelEntry_meas (f g : UnitTorusL2) :
    Measurable (fun ω => cancelEntry p ω f g) := by
  have hm (f) := (K₀).measurable.comp (y.field_meas f)
  have hn := (marker p).measurable.comp (hm g)
  have hk := measurable_operator_apply_random p.R
    (fun z => p.measurable.apply_continuousLinearMap z) hn
  simp only [cancelEntry,cancelMiddle,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
  exact continuous_inner.measurable.comp ((hm f).prodMk (hn.add ((marker p).measurable.comp hk)))

def cancelKernel (hs : 0 < y.S/16) (ω : Space Ω) (u : Pair) :=
  ((y.S^3:ℝ):ℂ) * cancelEntry p ω (physicalHeatVector hs u.1) (physicalHeatVector hs u.2)

theorem cancel_moment
    (hG : matrixCube G₀ (1/8)) (ha : y.a.ω = matrixSymbol G₀) (hd : 0 ≤ d)
    (hu : d ≤ 1) (he : ∀ i j, |G₀ i j - p.G i j| ≤ d) (hs : 0 < y.S/16)
    (hw : 0 < w) (hS : y.S = w^2) (hc : 0 ≤ C) (h : Arc.Convolution w C)
    (hn : 0 < n) (hv : Arc.Entries μ (2*n) hs w y.field D) (u : Pair) :
    Arc.Moment μ n (fun ω => ‖cancelKernel p hs ω u‖)
      (cancelCost β*d*C*D^2) := by
  let f : UnitTorus → UnitTorusL2 := physicalHeatVector hs
  let H : UnitTorusOperator := torusFourierHeat (y.S/16) hs.le
  let F (x : UnitTorus) (ω : Space Ω) := ‖H (y.field ω (f x))‖
  let A := Real.sqrt (C*w^4*(D/w^6)^2)
  have ht := y.positive
  have hβ := cancelCost_pos y.pos
  have hm (x) : Measurable (F x) := (H.measurable.comp (y.field_meas _)).norm
  have hg (x) : Arc.Moment μ (2*n) (F x) (1*A) := by
    rw [one_mul]
    exact cancel_leg_moment hs hn hw hc h y.field_meas hv x
  have hk : Measurable (fun ω => ‖cancelKernel p hs ω u‖) :=
    (measurable_const.mul (cancelEntry_meas p _ _)).norm
  have hz : y.S^3*(cancelCost β*d*y.S)*1*1*A^2 = cancelCost β*d*C*D^2 := by
    unfold A
    rw [Real.sq_sqrt (by positivity),hS]
    field_simp
    ring
  rw [←hz]
  refine Arc.Moment.pair (hm u.1) (hm u.2) hk zero_lt_one zero_lt_one
    (by positivity) (hg u.1) (hg u.2) (fun ω => ?_)
  simp only [cancelKernel,F,abs_of_nonneg (norm_nonneg _),norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ y.S^3)]
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht.le 3) (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (cancel_entry_bound p hG ha hd hu he hs ω _ _)
    (by positivity : 0 ≤ y.S^3)).trans_eq ?_
  unfold f H
  ring

end Critical.Shield.Reset.Comparison
end
