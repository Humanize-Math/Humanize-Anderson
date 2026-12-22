import PaperAlignment.CommonPowerTest

/-! The two heat-smoothed legs have fourth moments at the strength
of the native heat-kernel test. The statement also works at order 2n. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelEnergyTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


variable {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
  {V : Ξ → UnitTorusOperator} {n : ℕ}

private theorem kernel_trial (ht : 0 < t) (u : UnitTorusL2) :
    (∫ x, ‖⟪physicalHeatVector ht x,u⟫_ℂ‖^2) = ‖torusFourierHeat t ht.le u‖^2 :=
  trial_heat ht u

private theorem kernel_meas (ht : 0 < t) (hm : ∀ f, Measurable (fun z => V z f))
    (x : UnitTorus) :
    Measurable (fun q : Ξ × UnitTorus => ‖physicalHeatSmoothedKernel ht (V q.1) (q.2,x)‖^2) :=
  (((measurable_physicalHeatKernelField ht V hm).comp
      ((measurable_snd.prodMk (measurable_const (a := x))).prodMk measurable_fst)).norm.pow_const 2)

omit [IsProbabilityMeasure μ] in
private theorem sqrt_moment {F : Ξ → ℝ} (hc : 0 ≤ C)
    (h : Arc.Moment μ n (fun z => (F z)^2) C) :
    Arc.Moment μ (2*n) F (Real.sqrt C) := by
  simp only [Arc.Moment,pow_mul,Real.sq_sqrt hc,abs_sq,sq_abs] at h ⊢
  exact h

theorem cancel_leg_moment (ht : 0 < t) (hn : 0 < n)
    (hw : 0 < w) (hc : 0 ≤ C) (h : Arc.Convolution w C)
    (hm : ∀ f, Measurable (fun z => V z f)) (he : Arc.Entries μ (2*n) ht w V D)
    (x : UnitTorus) :
    Arc.Moment μ (2*n)
      (fun z => ‖torusFourierHeat t ht.le (V z (physicalHeatVector ht x))‖)
      (Real.sqrt (C*w^4*(D/w^6)^2)) := by
  let a (u : UnitTorus) := Arc.weight w x u * Arc.weight w u x
  let X (z : Ξ) (u : UnitTorus) := ‖physicalHeatSmoothedKernel ht (V z) (u,x)‖^2
  have ha (u) : 0 < a u := mul_pos (Arc.weight_pos hw _ _) (Arc.weight_pos hw _ _)
  have hc' : Continuous a := (Arc.weight_comp hw continuous_const continuous_id).mul
    (Arc.weight_comp hw continuous_id continuous_const)
  have hi := hc'.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hg (u) : Arc.Moment μ n (fun z => X z u) (a u*(D/w^6)^2) := by
    have hg' := he u x
    have eq : a u = (Arc.weight w u x)^2 := by
      unfold a Arc.weight
      rw [dist_comm x u,sq]
    rw [eq,←mul_pow]
    simp only [X,Arc.Moment,abs_sq,abs_of_nonneg (norm_nonneg _),
      pow_mul] at hg' ⊢
    exact hg'
  have hm' : Measurable (Function.uncurry X) := kernel_meas ht hm x
  have hb : (∫ u, a u) ≤ C*w^4 := (h x x).trans_eq (by simp [Arc.weight,physicalNonlinearWeight])
  have hj := (Arc.Moment.weighted volume hn (sq_nonneg (D/w^6)) X hm' a hc'.measurable hi ha hg).mono
    (mul_nonneg (integral_nonneg (fun u => (ha u).le)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have hk (z : Ξ) : (∫ u, X z u) =
      ‖torusFourierHeat t ht.le (V z (physicalHeatVector ht x))‖^2 :=
    kernel_trial ht (V z (physicalHeatVector ht x))
  simp_rw [hk] at hj
  exact sqrt_moment (by positivity) hj

end Critical.Shield.Reset.Comparison
end
