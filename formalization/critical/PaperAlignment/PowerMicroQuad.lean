import PaperAlignment.PowerMoments

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall

open Spatial
theorem fourth_pair {u v : UV} {D : ℝ} (hu : MassPower u 4 D) (hv : MassPower v 4 D) :
    Integrable (fun x => (‖u x‖ * ‖v x‖)^2) volume ∧
    (∫ x, (‖u x‖ * ‖v x‖)^2) ≤ D := by
  have he (x : UnitTorus) : (‖u x‖ * ‖v x‖)^2 ≤ (‖u x‖^4 + ‖v x‖^4)/2 := by
    nlinarith only [sq_nonneg (‖u x‖^2 - ‖v x‖^2)]
  have hi := (hu.1.add hv.1).div_const 2
  have h₀ : Integrable (fun x => (‖u x‖ * ‖v x‖)^2) volume := by
    refine hi.mono' (((Lp.aestronglyMeasurable u).norm.mul
      (Lp.aestronglyMeasurable v).norm).pow 2) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he x
  refine ⟨h₀,(integral_mono h₀ hi he).trans ?_⟩
  simp only [Pi.add_apply,integral_div,integral_add hu.1 hv.1]
  linarith only [hu.2,hv.2]

theorem fourth_delta {u v : UV} {D : ℝ} (hu : MassPower u 4 D) (hv : MassPower v 4 D)
    (F : C(UnitTorus, ℂ)) :
    ‖⟪u,torusMultiplication F v⟫_ℂ‖ ≤
      Real.sqrt (∫ x, ‖F x‖^2) * Real.sqrt D := by
  obtain ⟨hI,hD⟩ := fourth_pair hu hv
  have h₁ : MemLp (fun x => ‖F x‖) 2 volume :=
    (F.continuous.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have h₂ : MemLp (fun x => ‖u x‖ * ‖v x‖) 2 volume :=
    (memLp_two_iff_integrable_sq
      ((Lp.aestronglyMeasurable u).norm.mul (Lp.aestronglyMeasurable v).norm)).mpr hI
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun x => ‖F x‖) (g:=fun x => ‖u x‖ * ‖v x‖)
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by simpa using h₁) (by simpa using h₂)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hh
  rw [L2.inner_def]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_
    (hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) (Real.sqrt_nonneg _))))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [torusMultiplication_coe F v] with x hx
  rw [hx,RCLike.inner_apply,norm_mul,norm_mul,Complex.norm_conj]
  ring

end Critical.Shield.Method.Vary.Gauge.Room
end
