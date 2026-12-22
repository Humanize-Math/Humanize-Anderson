import PaperAlignment.PowerMicroTest
import Critical.SeedVolume

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Micro
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
open Alarm.OffBall Tangent.Even Tangent.Even.Pieces

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
   {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
   {ε ρ : ℝ} {D : Set UnitTorus} {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem cut_norm (f : RealTorusL2) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ᵐ z ∂(volume : Measure UnitTorus), |f z| ≤ b)
    (y : UnitTorus) (hρ : 0 < ρ) :
    ‖localCut f (show IsClosed (Metric.closedBall y ρ) from Metric.isClosed_closedBall).measurableSet‖ ≤ (4*ρ)^2 * b := by
  let D := Metric.closedBall y ρ
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  let F := localCut f hD
  have hball : (volume : Measure UnitTorus).real D ≤ (4*ρ)^4 := by
    refine (measureReal_mono (Metric.closedBall_subset_ball (by linarith only [hρ] : ρ < 2*ρ)
      (x:=y))).trans ?_
    simpa only [← mul_assoc, show (2:ℝ)*2=4 by norm_num] using Seed.ball_upper y (show 0 < 2*ρ by positivity)
  have he : ∀ᵐ z ∂(volume : Measure UnitTorus), ⟪F z,F z⟫_ℝ ≤ D.indicator (fun _ => b^2) z := by
    filter_upwards [localCut_ae f hD,hf] with z hz ht
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs]
    change |localCut f hD z|^2 ≤ _
    rw [hz]
    by_cases h : z ∈ D
    · simp only [Set.indicator_of_mem h]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    · simp [Set.indicator_of_not_mem h]
  apply le_of_sq_le_sq _ (by positivity)
  change ‖F‖^2 ≤ _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine (integral_mono_ae (L2.integrable_inner F F)
    ((integrable_const (b^2)).indicator hD) he).trans ?_
  rw [integral_indicator hD,setIntegral_const,smul_eq_mul,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right hball (sq_nonneg _)

def mollifierCap (φ : UnitTorusMollifier) : ℝ :=
  (mollifierStencil 4 φ.radius).card * φ.bound

theorem mollifierCap_nn (φ : UnitTorusMollifier) : 0 ≤ mollifierCap φ :=
  mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (φ.bounded 0))

theorem test_cap (φ : UnitTorusMollifier) (hε : 0 < ε) (hlim : ε ≤ 1) (x : UnitTorus) :
    ∀ᵐ z ∂(volume : Measure UnitTorus), |φ.test hε x z| ≤ mollifierCap φ / ε^4 := by
  filter_upwards [microscopicNoiseTest_coe hε φ.radius_nonneg φ.smooth.continuous.measurable
    φ.support φ.bounded x] with z hz
  unfold UnitTorusMollifier.test mollifierCap
  rw [hz,mul_div_assoc]
  exact torusRealMollifier_abs_le le_rfl φ.radius_nonneg
    (fun z hz => realMollifierDilation4_support hε φ.support z
      (lt_of_le_of_lt (mul_le_of_le_one_left φ.radius_nonneg hlim) hz))
    (realMollifierDilation4_abs_bound hε φ.bounded) _

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
