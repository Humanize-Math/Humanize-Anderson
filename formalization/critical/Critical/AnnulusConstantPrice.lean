import Critical.AnnulusConstantIntegral

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularConstantPriceBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Shot

local instance annularConstantPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularConstantPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local

open scoped ScoreNoise




variable (p : s.Shot y) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "j₀" => s.grid.firstFace y
local notation "E₀" => h.safe (s.grid.firstFace y)

/-- Error in the frozen constant-mode formula. Only the feedback is
charged on retained samples, with no derivative of their indicator. -/
theorem calibration_error (hs : (a₀).S ≤ 1) {K : ℝ}
    (hk : (Room.motionBudget s:ℝ)*‖h.combined (coord ((j₀)+1)) j₀‖ ≤ K) :
    |p.calibration h + w.2.1.2.1 * (a₀).responseEnergy (ν₀) -
        (∫ z in E₀, p.tested h (h.feedback j₀) z ∂ν₀)| ≤
      ((K+|w.2.1.2.1|)*(2/β)^2) * (ν₀).real (E₀)ᶜ := by
  let D := h.uniformRate j₀ j₀
  let g := w.2.1.2.1
  let F (z) := p.tested h D z + g*‖(a₀).response z‖^2
  have ht := p.uniform_integrable h hs
  have hr := ((a₀).response_square_integrable (ν₀) hs).const_mul g
  have hi : Integrable F ν₀ := ht.add hr
  have he : (∫ z in E₀, F z ∂ν₀) =
      ∫ z in E₀, p.tested h (h.feedback j₀) z ∂ν₀ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (h.safe_meas p.bound),
      ae_restrict_of_ae (p.tested_split h)] with z hz hh
    simp only [F,D,g,hh hz]
    ring
  have hc : p.calibration h + g * (a₀).responseEnergy (ν₀) = ∫ z, F z ∂ν₀ := by
    rw [p.calibration_eq h,Contact.responseEnergy,← integral_const_mul,← integral_add ht hr]
  rw [hc,← integral_add_compl (h.safe_meas p.bound) hi,he,add_sub_cancel_left,
    ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) ?_
  intro z _
  have hn := (h.uniform_bound j₀ p.bound z).trans hk
  have hK := (norm_nonneg _).trans hn
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖(a₀).response z‖),add_mul]
  have hv := pow_le_pow_left₀ (norm_nonneg _) ((a₀).response_le hs z) 2
  exact add_le_add ((p.tested_bound h D z).trans
    (mul_le_mul hn hv (sq_nonneg _) hK)) (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

theorem calibrated (hs : (a₀).S ≤ 1) {K : ℝ}
    (hk : (Room.motionBudget s:ℝ)*‖h.combined (coord ((j₀)+1)) j₀‖ ≤ K)
    (hc : (a₀).base*|∫ z, Alarm.Kernel.constant (a₀).field z ∂ν₀| ≤ 1/4)
    (hf : |∫ z in E₀, p.tested h (h.feedback j₀) z ∂ν₀| ≤ w.2.1.2.1/8)
    (hb : ((K+|w.2.1.2.1|)*(2/β)^2) * (ν₀).real (E₀)ᶜ ≤ w.2.1.2.1/8) :
    w.2.1.2.1/4 ≤ -p.calibration h ∧
      -p.calibration h ≤ w.2.1.2.1*((2/β)^2 + 1/4) := by
  have hz : (a₀).a.ω 0 = 1 := by
    change matrixSymbol h.data.G 0 = 1
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  have hg : 0 ≤ w.2.1.2.1 := by linarith only [(abs_nonneg _).trans hf]
  have hl := mul_le_mul_of_nonneg_left ((a₀).responseEnergy_lower (ν₀) hs hz hc) hg
  have hu := mul_le_mul_of_nonneg_left ((a₀).responseEnergy_le (ν₀) hs) hg
  have he := abs_le.mp ((p.calibration_error h hs hk).trans hb)
  obtain ⟨hl',hu'⟩ := abs_le.mp hf
  constructor <;> linarith only [he.1,he.2,hl,hu,hl',hu']

end Shot
end Gauge
end Critical.Shield.Method.Vary
