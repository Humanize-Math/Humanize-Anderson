import Critical.TransitHeatLift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatActionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Backheat
open Finset


local notation "μ" => (volume : Measure UnitTorus)

def localEnergy {t : ℝ} (ht : 0 < t) (T : UnitTorusOperator) (c : UnitTorus) (R : ℝ) :=
  ∫ p, (LocalAverage.cutoff c (2*R) p.1)^2 *
    ((LocalAverage.cutoff c (2*R) p.2)^2 * ‖physicalHeatSmoothedKernel ht T p‖^2) ∂((μ).prod μ)

theorem local_nonneg {t : ℝ} (ht : 0 < t) (T : UnitTorusOperator) (c : UnitTorus) (R : ℝ) :
    0 ≤ localEnergy ht T c R :=
  integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem restriction_pair (c : UnitTorus) (r : ℝ) (u v : UnitTorusL2) :
    ⟪u,LocalAverage.restrict c r v⟫_ℂ = ⟪LocalAverage.restrict c r u,v⟫_ℂ :=
  torusMultiplication_symmetric
    ⟨fun x => (LocalAverage.cutoff c r x:ℂ),
      Complex.continuous_ofReal.comp (LocalAverage.cutoff c r).continuous⟩
    (fun _ => Complex.conj_ofReal _) u v

/-- Only heat kernel pairs inside distance 4R of the observation are needed. -/
theorem local_action {t : ℝ} (ht : 0 < t) (T : UnitTorusOperator) (c : UnitTorus) (R : ℝ)
    (f : UnitTorusL2) :
    ‖LocalAverage.restrict c (2*R)
      (torusFourierHeat t ht.le (T (torusFourierHeat t ht.le (LocalAverage.restrict c (2*R) f))))‖^2 ≤
      localEnergy ht T c R * ‖f‖^2 := by
  let S := torusFourierHeat (L := 1) t ht.le
  let C := LocalAverage.restrict c (2*R)
  let a := LocalAverage.cutoff c (2*R)
  let H := physicalHeatVector (L := 1) ht
  let K := physicalHeatSmoothedKernel ht T
  have he : Integrable (fun p => (a p.1)^2 * ((a p.2)^2 * ‖K p‖^2)) ((μ).prod μ) :=
    (((a.continuous.comp continuous_fst).pow 2).mul
      (((a.continuous.comp continuous_snd).pow 2).mul
        ((continuous_physicalHeatSmoothedKernel ht T).norm.pow 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun x => ‖C (S (T (S (C f)))) x‖^2) μ :=
    (Lp.memLp (C (S (T (S (C f)))))).integrable_norm_pow (p := 2) (by decide)
  rw [← complexL2_integral_norm_sq,localEnergy,integral_prod _ he,← integral_mul_const]
  refine integral_mono_ae hc (he.integral_prod_left.mul_const _) ?_
  filter_upwards [LocalAverage.acts c (2*R) (S (T (S (C f)))),
    physicalHeat_apply_eventuallyEq_inner ht (T (S (C f)))] with x hy hx
  let g := T.adjoint (H x)
  have hu : ‖C (S g)‖^2 = ∫ y, (a y)^2 * ‖K (x,y)‖^2 ∂μ := by
    rw [← complexL2_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [LocalAverage.acts c (2*R) (S g),
      physicalHeat_apply_eventuallyEq_inner ht g] with y he hy'
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (LocalAverage.cutoff_range _ _ _).1,
      mul_pow,hy',norm_inner_symm]
    unfold g
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  change ‖C (S (T (S (C f)))) x‖^2 ≤ (∫ y, (a x)^2 * ((a y)^2 * ‖K (x,y)‖^2) ∂μ)*‖f‖^2
  rw [hy,norm_mul,Complex.norm_real,Real.norm_of_nonneg (LocalAverage.cutoff_range _ _ _).1,
    mul_pow,hx,integral_const_mul,← hu,mul_assoc,← mul_pow ‖C (S g)‖ ‖f‖,
    ← ContinuousLinearMap.adjoint_inner_left,← torusFourierHeat_inner_symmetric,
    restriction_pair]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (C (S g)) f) 2)
    (sq_nonneg (a x))

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
