import Critical.TransitArcWaveScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPlaneLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Tangent LinearFlow LinearFlow.Meter TwoLoop.Physical Strip Alarm.OffBall
local notation "t₀" => radiusTime y
local notation "m₀" => refSum (radiusTime y) 0 (0:Grid 4)
variable {n : ℕ}


open TwoLoop.Return
variable {k : Grid 4} {t : ℝ}


local notation "E₀" => UnitTorusL2
local notation "μ" => (volume : Measure UnitTorus)
variable {R : ℝ} {a : UnitTorus}

theorem phase_inner (hr : 0 < R) (hk : lowProbe k)
    {u : UnitTorusDomain} (hu : Screen.Supported u (testing R a)) :
    ‖⟪dif k a,(u:E₀)⟫_ℂ‖ ≤ (256*R*(4*R)^2)*‖(u:E₀)‖ := by
  let E := Metric.ball a (2*R)
  have he : MeasurableSet E := measurableSet_ball
  let v := restrictedTorusL2 E he (dif k a)
  have hv : ⇑v =ᵐ[μ] E.indicator (dif k a) := MemLp.coeFn_toLp _
  have hh : ⟪dif k a,(u:E₀)⟫_ℂ = ⟪v,(u:E₀)⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv,hu] with y hy h'
    by_cases hz : y ∈ E
    · rw [hy,indicator_of_mem hz]
    have hn : y ∉ testing R a := fun he' => hz (Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp he') (by linarith only [hr])))
    rw [h' hn,inner_zero_right,inner_zero_right]
  have hs : ‖v‖ ≤ 256*R*‖piece E he‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv,piece_ae E he,dif_value k a] with y hy hp hd
    rw [hy,hp]
    by_cases hz : y ∈ E
    · rw [indicator_of_mem hz,indicator_of_mem hz,norm_one,mul_one,hd]
      exact (turn_diff (wave_size hk) a y).trans
        (by linarith only [Metric.mem_ball.mp hz])
    rw [indicator_of_not_mem hz,indicator_of_not_mem hz,norm_zero,mul_zero]
  rw [hh]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (norm_nonneg _))
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [piece_sq,← pow_mul]
  exact (ball_upper a (by positivity : 0 < 2*R)).trans_eq (by ring)

theorem phase_size (k : Grid 4) (x : UnitTorus) : ‖dif k x‖ ≤ 2 := by
  apply (norm_sub_le ..).trans
  rw [norm_smul,turn_norm,(torusOperatorMode_orthonormal 1).norm_eq_one _,
    (torusOperatorMode_orthonormal 1).norm_eq_one _]
  norm_num

end Gauge.Shot
end Critical.Shield.Method.Vary
