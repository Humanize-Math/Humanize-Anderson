import Critical.TransitArcGreenWindow
import Critical.CollarPlateau
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance ArcGreenRmsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ArcGreenRmsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}



theorem pulsePrice_window (o : Optic Z β) (q : Plan β) (ξ H : ℝ)
    (hb : β ≤ 1) (hA : 0 ≤ A) {F : ℝ} (hF : 1 ≤ F) :
    pulsePrice o q ξ A H (20*Real.log F) ≤ pulsePrice o q ξ A H 0 * F := by
  have he : pulsePrice o q ξ A H (20*Real.log F) =
      pulsePrice o q ξ A H 0 * Real.exp (6*speed β*(20*Real.log F)) := by
    unfold pulsePrice
    rw [mul_zero,zero_add,Real.exp_add]
    ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (pulsePrice_nonneg o q ξ H 0 hA)
  refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (zero_lt_one.trans_le hF))
  unfold speed
  linarith only [mul_le_mul_of_nonneg_right hb (Real.log_nonneg hF),Real.log_nonneg hF]

theorem RMS.plateau {y : UnitTorus} {R : ℝ} {Q : UnitTorusOperator}
    {ρ : Critical.Collar.Radius} (hp : Critical.Collar.Plateau Q ρ (Metric.ball y R))
    (hr : R ≤ d) (hA : 0 ≤ A) (h : RMS u d (A^2)) :
    ‖Q u‖ ≤ d^2 * A := by
  refine le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    ((hp.mass Metric.isOpen_ball.measurableSet u).trans ?_)
  rw [mul_pow,←pow_mul]
  have hi : Integrable (fun x => ‖u x‖^2) (ν) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)
  exact (setIntegral_mono_set hi.integrableOn (.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hz => Metric.ball_subset_ball hr hz)).trans (h y)

theorem RMS.local_column {F : ℝ} {y : UnitTorus} {R : ℝ} {Q : UnitTorusOperator}
    {ρ : Critical.Collar.Radius} (hp : Critical.Collar.Plateau Q ρ (Metric.ball y R))
    (hF : 1 ≤ F) (hr : R ≤ d) (hd : 0 ≤ d) (hu : d ≤ 8*(w/F^8))
    (hw : 0 < w) (hA : 0 ≤ A) (hB : A ≤ B*F)
    (h : RMS (((w^4:ℝ):ℂ) • u) d (A^2)) :
    ‖Q u‖ ≤ 64*B*(F⁻¹)^12/w^2 := by
  have ht := h.plateau hp hr hA
  have hf := zero_lt_one.trans_le hF
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left (hA.trans hB) hf
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at ht
  refine le_of_mul_le_mul_left (ht.trans ((mul_le_mul (pow_le_pow_left₀ hd hu 2)
    hB hA (by positivity)).trans ?_)) (by positivity)
  calc
    _ = w^4 * (64*B*(F⁻¹)^15/w^2) := by field_simp; ring
    _ ≤ _ := by
      have he := pow_le_pow_of_le_one (inv_nonneg.mpr hf.le) (inv_le_one_of_one_le₀ hF)
        (by decide : 12 ≤ 15)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) (sq_nonneg _)) (by positivity)

end Critical.Shield.Spatial
