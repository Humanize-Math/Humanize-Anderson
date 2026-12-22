import Critical.BornIdentity
import Critical.OuterMultiply
import Critical.OuterQuadratic

/-! The Green response is of degree one in the original noise.
This permits multiplication by the same, dependent potential. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornTrialMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory Born
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable
local instance bornTrialVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

theorem mode_closed : ClosedScalar W (ξ φ W i k) := by
  refine ClosedScalar.of_ae ?_ (Ward.mode_eq W φ i k).symm
  exact (chaos W).add_mem (chaos_linear W _) ((chaos W).smul_mem Complex.I (chaos_linear W _))

theorem response_closed (h : matrixCube Q (1/8)) (ht : 0 < τ) (l : I) :
    ClosedChaos W (response φ W i h τ l) := by
  intro j
  simp_rw [response_repr φ W i j h ht]
  exact (mode_closed φ W i (j-l)).smul _

theorem response_zero {t : ℝ} (h : matrixCube Q (1/8)) (ht : 0 < t)
    {A : ℝ} (hs : Stay.Second μ (noise φ W i) A) :
    Stay.Second μ (response φ W i h t 0) (t^2*A) := by
  let K := Shield.Alarm.Mass.green (matrixHeat Q h) t
  have hk : ‖K‖ ≤ t := by
    unfold K Shield.Alarm.Mass.green RealAxis.HeatSymbol.shortGreen
    refine (torusFourierMultiplier_norm_le _ _ _).trans_eq ?_
    simp only [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),
      Real.sq_sqrt ht.le]
  have hm : Measurable (noise φ W i) :=
    ((torusMultiplicationCLM (L := 1)).continuous.measurable.comp
      (φ.measurable_sample W i.ε)).apply_continuousLinearMap oneMode
  have hu := (hs.integrable.const_mul (t^2))
  have hb (z : Ω) : ‖K (noise φ W i z)‖^2 ≤ t^2*‖noise φ W i z‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((K.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg _))) _
  have hi : Integrable (fun z => ‖K (noise φ W i z)‖^2) μ := by
    refine hu.mono' (((K.continuous.measurable.comp hm).norm.pow_const _).aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb z
  refine ⟨hi,(integral_mono hi hu hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hs.bound (sq_nonneg _)

end Critical.Trajectory.FirstContact.Outer
