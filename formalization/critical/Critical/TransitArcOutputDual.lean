import Critical.TransitArcOutput

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance arcDualProjectedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
namespace Gauge.Strip
open Alarm.OffBall
open scoped MeasureTheory ProbabilityTheory

local notation "μ" => (volume : Measure UnitTorus)


variable {n : ℕ} {w : ℝ} (u : Cubes n)
local notation "E₀" => UnitTorusL2
local notation "S₀" => unitCoarseGridSource n u


theorem output_weight (hw : 0 < w) (hu : w ≤ 1) (hn : 0 < n) (hq : 1/(n:ℝ) ≤ w)
    (a : ℂ) (f : E₀) (hs : ‖a • output u f‖ ≤ 1) :
    ‖Decay.weight (screeningDistanceWeight (unitCoarseGridCentre n u) w 1)
      (a • output u f)‖ ≤ Real.exp 5 := by
  refine le_trans ?_ (mul_le_of_le_one_right (Real.exp_pos _).le hs)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let ψ := screeningDistanceWeight (unitCoarseGridCentre n u) w 1
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight ψ) (a • output u f),
    Lp.coeFn_smul a (output u f),output_ae u f] with x hx he hp
  rw [Decay.weight,hx,norm_mul]
  by_cases hz : x ∈ S₀
  · have hd := Metric.mem_closedBall.mp (unitCoarseGridSource_subset_ball hn u hz)
    have hb : ψ x ≤ 5 := by
      refine (screeningDistanceWeight_bounds _ _ hw hu zero_le_one).2.trans ?_
      rw [one_div,inv_mul_le_iff₀ hw]
      linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four (dist_nonneg (x:=x)
        (y:=unitCoarseGridCentre n u)),hd,hq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change ‖(Real.exp (ψ x):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hb
  rw [he,Pi.smul_apply,hp,indicator_of_not_mem hz,smul_zero,norm_zero,mul_zero,mul_zero]

theorem output_dual (hw : 0 < w) (hu : w ≤ 1) (hn : 0 < n) (hq : 1/(n:ℝ) ≤ w)
    {C : ℝ} (f : E₀) (hc : 0 ≤ C)
    (h : ∀ g : E₀, ‖g‖ ≤ 1 →
      ‖Decay.weight (screeningDistanceWeight (unitCoarseGridCentre n u) w 1) g‖ ≤ Real.exp 5 →
      ‖⟪f,g⟫_ℂ‖ ≤ C) :
    ‖output u f‖ ≤ C := by
  rcases (norm_nonneg (output u f)).eq_or_lt with he|hp
  · exact he.ge.trans hc
  let a : ℂ := ↑(‖output u f‖⁻¹)
  have he : ‖a‖ = ‖output u f‖⁻¹ := by
    unfold a
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hs : ‖a • output u f‖ ≤ 1 := by rw [norm_smul,he,inv_mul_cancel₀ hp.ne']
  have hh := h _ hs (output_weight u hw hu hn hq a f hs)
  rw [norm_inner_symm,inner_smul_left,← output_inner,norm_mul,Complex.norm_conj,he,
    inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq,← mul_assoc,
    inv_mul_cancel₀ hp.ne',one_mul] at hh
  exact hh

end Gauge.Strip
end Critical.Shield.Method.Vary
