import Critical.TransitPointMoment

/-! The time component is zero when one changes only the
physical parameters. The block-to-terminal identity uses just the
linear equality of the velocities, including their sign. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMidRowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open scoped ENNReal
open Tangent Tangent.Match
open Trajectory (direction)
open Lifts (MatrixData)
variable {a : ℝ} {X : Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}



variable {v : Input}

theorem aligned_row (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : forward a w.2.1.2.1 X = -v) :
    ∀ᵐ z ∂ν, p.blockRow h a X U z = -p.terminal h v (p.shiftedJet h v U) z := by
  filter_upwards [p.tangentMap_eq h hw v] with z hz
  rw [blockRow,forwardMap,LinearMap.comp_apply,hx,map_neg,hz,noiseRow,
    terminal,terminal,sandwich,sandwich,shiftedJet,
    add_mul,← add_assoc,mul_add,smul_add,neg_add,Complex.ofReal_neg,neg_smul,neg_neg]
  simp only [neg_smul,neg_neg,mul_add,smul_add,neg_add]

private theorem mid_moment {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (hm : μ univ ≤ 1) {f : Z → ℂ} (hf : AEStronglyMeasurable f μ)
    {g : Z → ℝ} (he : ∀ᵐ z ∂μ, ‖f z‖^2 = g z)
    {D : ℝ} (hd : 0 ≤ D) (hc : eLpNorm f 128 μ ≤ ENNReal.ofReal D) : Cost μ g D := by
  have hh : eLpNorm f ((2:ℕ):ℝ≥0∞) μ ≤ ENNReal.ofReal D := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num :
      ((2:ℕ):ℝ≥0∞) ≤ 128) hf).trans ?_
    exact (mul_le_of_le_one_right bot_le
      (ENNReal.rpow_le_one hm (by norm_num))).trans hc
  have hi : MemLp f ((2:ℕ):ℝ≥0∞) μ := ⟨hf,hh.trans_lt ENNReal.ofReal_lt_top⟩
  have hi' := hi.integrable_norm_pow (by decide)
  refine ⟨hi'.congr he,?_⟩
  rw [← integral_congr_ae he]
  have hx := pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hd hh) 2
  rw [hi.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)] at hx
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at hx
  have hp : 0 ≤ ∫ z, ‖f z‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hp _),← Real.rpow_mul_natCast hp,
    inv_mul_cancel₀ (by norm_num : ((2:ℕ):ℝ) ≠ 0),Real.rpow_one] at hx
  exact hx


theorem aligned_points (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : forward a w.2.1.2.1 X = -v)
    (hm : AEStronglyMeasurable U ν) {D : ℝ} (hd : 0 ≤ D)
    (he : p.blockNorm h a X U ≤ ENNReal.ofReal D) :
    p.Points h v U D := by
  have hu : (ν) univ ≤ 1 := (Measure.restrict_le_self _).trans measure_univ.le
  have hr := p.aligned_row h hw hx (U := U)
  have hr' : AEStronglyMeasurable (p.blockRow h a X U) ν :=
    (p.terminal_meas h hw v hm).neg.congr (hr.mono fun _ hz => hz.symm)
  refine ⟨hm,.of_forall fun t => ?_⟩
  have hc : Continuous (fun T : UnitTorusOperator => (((a₀).S^3:ℝ):ℂ) *
      physicalHeatSmoothedKernel (warm_pos (a₀).positive) T t) := by
    unfold physicalHeatSmoothedKernel
    fun_prop
  have hg : AEStronglyMeasurable (p.blockEntry h a X U t) ν :=
    hc.comp_aestronglyMeasurable hr'
  refine mid_moment hu hg ?_ hd ((le_iSup _ t).trans he)
  filter_upwards [hr] with z hz
  rw [blockEntry,hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg (a₀).positive.le _),power,physicalHeatSmoothedKernel,
    ContinuousLinearMap.neg_apply,inner_neg_right,norm_neg,physicalHeatSmoothedKernel,mul_pow,← pow_mul]

end Gauge.Shot
end Critical.Shield.Method.Vary
