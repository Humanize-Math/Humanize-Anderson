import Critical.AnnulusEvenResponse
import Critical.SeedVolume

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 120000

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
def readingCost (ℓ : ℝ) := Reading.report_bound.choose * (2*(|ℓ|+1))^4

theorem readingCost_pos (ℓ : ℝ) : 0 ≤ readingCost ℓ :=
  mul_nonneg Reading.report_bound.choose_spec.1 (by positivity)

theorem trim_self (A y : ℝ) : |trim A y| ≤ |y| := by
  refine abs_le.mpr ⟨le_max_of_le_right (le_min ?_ (neg_abs_le _)),max_le ?_ ?_⟩
  · exact (neg_nonpos.mpr (abs_nonneg y)).trans (Real.exp_pos _).le
  · exact (neg_nonpos.mpr (Real.exp_pos _).le).trans (abs_nonneg y)
  exact (min_le_right _ _).trans (le_abs_self _)

theorem cube_volume {r : ℝ} (hr : 0 < r) (ℓ : ℝ) (u : UnitTorus) :
    ((volume : Measure UnitTorus).prod (volume : Measure UnitTorus)).real (cube r ℓ u) ≤
      r^8 * (2*(|ℓ|+1))^4 := by
  have he : cube r ℓ u ⊆ Metric.ball u (r/2) ×ˢ Metric.ball u ((|ℓ|+1)*r) := by
    intro x hx
    refine ⟨hx.1,(dist_triangle x.2 x.1 u).trans_lt ?_⟩
    rw [dist_comm x.2 x.1]
    have ha := hx.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr.le)
    linarith only [ha,hx.1,hr]
  refine (measureReal_mono he).trans ?_
  rw [Measure.real,Measure.prod_prod, ENNReal.toReal_mul]
  exact (mul_le_mul (Seed.ball_upper u (half_pos hr))
    (Seed.ball_upper u (by positivity : 0 < (|ℓ|+1)*r)) ENNReal.toReal_nonneg
    (by positivity)).trans_eq (by ring)

theorem cube_cost (p : s.Shot y) (h : s.Room w)
    (hu : (h.contact p.bound p.arc).S ≤ 1) {r : ℝ} (hr : 0 < r)
    (ℓ : ℝ) (T : UnitTorusOperator) (u : UnitTorus) :
    ‖p.cubeIntegral h r ℓ T u‖ ≤ readingCost ℓ * (h.contact p.bound p.arc).S * ‖T‖ := by
  let a := h.contact p.bound p.arc
  have hi := a.positive
  have hc := Reading.report_bound.choose_spec.1
  unfold cubeIntegral
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (r^8)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((norm_setIntegral_le_of_norm_le_const
    (C:=Reading.report_bound.choose*a.S*‖T‖) (measure_lt_top _ _) ?_).trans
    (mul_le_mul_of_nonneg_left (cube_volume hr ℓ u) (by positivity))) (by positivity)).trans_eq ?_
  · intro x _
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (Reading.report_bound.choose_spec.2 hi hu T x)
  change _ = readingCost ℓ * a.S * ‖T‖
  unfold readingCost
  field_simp
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
