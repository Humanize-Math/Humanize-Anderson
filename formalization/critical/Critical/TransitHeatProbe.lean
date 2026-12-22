import Critical.TransitHeatInsert
import Critical.LocalUpperActual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatProbeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot.Backheat

/-- The measured source has exponentially small exterior mass in the
rescaled radius, uniformly in its normalization convention. -/
theorem localized_probe {r R b K : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hb : 0 ≤ b)
    (hR : 0 < R) (h : m.Localized r b K) (x : UnitTorus) (i) :
    CloseTo x (4*R) (Real.exp (-(2*b/3)*(R/r))*K) ((m.probes r).p i x) := by
  let f := (m.probes r).p i x
  let C := LocalAverage.restrict x R
  let u := Decay.weight (screeningDistanceWeight x r b) f
  refine ⟨C f,?_,?_⟩
  · filter_upwards [(LocalAverage.support x hR).2 f] with y hy
    intro hd
    exact hy.2 (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x i) (Real.exp_pos _).le)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub f (C f),LocalAverage.acts x R f,
    torusMultiplication_coe (unitTorusExponentialWeight (screeningDistanceWeight x r b)) f]
    with y he h₁ h₂
  rw [he,Pi.sub_apply,h₁,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (LocalAverage.cutoff_range _ _ _).2)]
  rcases lt_or_ge (dist y x) R with hi|hi
  · rw [LocalAverage.cutoff_on _ hR y hi,sub_self,zero_mul]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  rw [Decay.weight,h₂,norm_mul]
  change _ ≤ _ * (‖(Real.exp (screeningDistanceWeight x r b y):ℂ)‖ * ‖f y‖)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right ((sub_le_self _ (LocalAverage.cutoff_range _ _ _).1).trans
    (Real.one_le_exp_iff.mpr ?_)) (norm_nonneg _)
  have he' : (2*b/3)*(R/r) ≤ screeningDistanceWeight x r b y := by
    refine le_trans ?_ (screeningDistanceWeight_bounds x y hr hu hb).1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num : (0:ℝ) ≤ 3)) (by positivity : 0 ≤ b/r))
    field_simp
    ring
  linarith

end Gauge
end Critical.Shield.Method.Vary
