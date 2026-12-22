import Critical.TransitHeatRarePower
import Critical.SeedVolume

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarZoneInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


open Backheat
local instance transitHeatFarZoneProbability : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "ν₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

variable {μ : Measure Y} {T : Y → UnitTorusOperator}


private theorem integrate_stripe {R D H : ℝ} (hr : 0 < R) (hh : 0 ≤ H)
    {f : UnitTorus × UnitTorus → ℝ} (hi : Integrable f ν₂)
    (hf : ∀ x, f x ≤ D+(if dist x.1 x.2 ≤ R then H else 0)) :
    (∫ x, f x ∂ν₂) ≤ D+H*(4*R)^4 := by
  rw [integral_prod f hi]
  have he := (integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1
  refine (integral_mono_ae hi.integral_prod_left (integrable_const (D+H*(4*R)^4)) ?_).trans_eq
    (by simp)
  filter_upwards [he] with x hx
  let B := Metric.ball x (2*R)
  have hg : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hh' : Integrable (B.indicator (fun _ => H)) volume :=
    (integrable_const _).indicator hg
  have hb : ∀ y, f (x,y) ≤ D + B.indicator (fun _ => H) y := by
    intro y
    refine (hf _).trans (add_le_add le_rfl ?_)
    by_cases hz : dist x y ≤ R
    · have hB : y ∈ B := by unfold B; rw [Metric.mem_ball,dist_comm]; linarith
      simp only [if_pos hz,indicator_of_mem hB,le_refl]
    · simp only [if_neg hz]
      exact indicator_nonneg (fun _ _ => hh) _
  refine (integral_mono hx ((integrable_const _).add hh') hb).trans ?_
  simp only [Pi.add_apply,integral_add (integrable_const _) hh',integral_const,
    integral_indicator hg,setIntegral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,measure_univ,ENNReal.toReal_one,one_mul]
  have hB : (volume : Measure UnitTorus).real B ≤ (4*R)^4 := by
    exact (ball_upper x (by positivity : 0 < 2*R)).trans_eq
      (show (2*(2*R))^4 = (4*R)^4 by ring)
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hB hh).trans_eq (mul_comm _ _))

theorem reading_kernel (R : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    reading a R x = a.S^3*‖physicalHeatSmoothedKernel (warm_pos a.positive) R x‖ := by
  rw [Backheat.reading,Backheat.pulse,Backheat.pulse,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg a.positive.le]
  unfold physicalHeatSmoothedKernel
  ring

private theorem scalar_meas [IsFiniteMeasure μ] (hs : AEStronglyMeasurable T μ) :
    AEStronglyMeasurable (fun x : (UnitTorus × UnitTorus) × Y =>
      a.S^3*‖physicalHeatSmoothedKernel (warm_pos a.positive) (T x.2) x.1‖)
      ((ν₂).prod μ) := by
  let H := physicalHeatVector (L := 1) (warm_pos a.positive)
  have hc : Continuous (fun x : (UnitTorus × UnitTorus) × UnitTorusOperator =>
      a.S^3*‖⟪H x.1.1,x.2 (H x.1.2)⟫_ℂ‖) := by
    have hh : Continuous H := continuous_physicalHeatVector _
    exact continuous_const.mul (((hh.comp continuous_fst.fst).inner
      (continuous_snd.clm_apply (hh.comp continuous_fst.snd))).norm)
  have hu : AEStronglyMeasurable (fun x : (UnitTorus × UnitTorus) × Y => x.1) ((ν₂).prod μ) :=
    measurable_fst.aestronglyMeasurable
  have hv : AEStronglyMeasurable (T ∘ Prod.snd) ((ν₂).prod μ) :=
    hs.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hp := hc.comp_aestronglyMeasurable (hu.prodMk hv)
  exact hp

private theorem reading_meas [IsFiniteMeasure μ] (hs : AEStronglyMeasurable T μ) :
    AEStronglyMeasurable (fun x : (UnitTorus × UnitTorus) × Y => reading a (T x.2) x.1)
      ((ν₂).prod μ) := by
  refine (scalar_meas a hs).congr (.of_forall fun x => ?_)
  exact (reading_kernel a _ _).symm

def sizeKernel (T : UnitTorusOperator) :=
  ∫ x, ‖physicalHeatSmoothedKernel (warm_pos a.positive) T x‖ ∂ν₂

/-- Move a uniform weighted bound through the spatial integral. Only
pairs in the diagonal strip incur a loss, in dimension four its volume
is bounded by the fourth power of the spatial radius. -/
theorem reading_zone [IsFiniteMeasure μ] (hs : AEStronglyMeasurable T μ)
    {g : Y → ℝ} (hg : AEStronglyMeasurable g μ) (hn : ∀ z, 0 ≤ g z)
    {R D H : ℝ} (hr : 0 < R) (hh : 0 ≤ H)
    (he : ∀ x : UnitTorus × UnitTorus,
      Integrable (fun z => g z * reading a (T z) x) μ ∧
        (∫ z, g z * reading a (T z) x ∂μ) ≤ D + if dist x.1 x.2 ≤ R then H else 0) :
    Integrable (fun z => g z * sizeKernel a (T z)) μ ∧
      (∫ z, g z * sizeKernel a (T z) ∂μ) ≤ (D + H*(4*R)^4) / a.S^3 := by
  let F (x : (UnitTorus × UnitTorus) × Y) := g x.2*reading a (T x.2) x.1
  have hm : AEStronglyMeasurable F ((ν₂).prod μ) :=
    (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul (reading_meas a hs)
  have ho : Integrable F ((ν₂).prod μ) := by
    refine (integrable_prod_iff hm).mpr ⟨.of_forall fun x => (he x).1,?_⟩
    refine (integrable_const (D+H)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine le_trans (le_of_eq ?_) ((he x).2.trans (add_le_add le_rfl (by split <;> first | exact hh | exact le_rfl)))
    exact integral_congr_ae (.of_forall fun z => Real.norm_of_nonneg
      (mul_nonneg (hn _) (reading_nonneg _ _ _)))
  have heq (z : Y) : (∫ x, F (x,z) ∂ν₂) = a.S^3 * (g z * sizeKernel a (T z)) := by
    simp only [F,reading_kernel,sizeKernel,integral_const_mul]
    ring
  have hu := ho.integral_prod_right
  change Integrable (fun z => ∫ x, F (x,z) ∂ν₂) μ at hu
  simp_rw [heq] at hu
  have ha := pow_pos a.positive 3
  have hv := hu.const_mul (a.S^3)⁻¹
  simp only [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at hv
  refine ⟨hv,(le_div_iff₀' ha).mpr ?_⟩
  rw [← integral_const_mul]
  simp_rw [← heq]
  rw [← integral_prod_symm _ ho,integral_prod _ ho]
  exact integrate_stripe hr hh ho.integral_prod_left (fun x => (he x).2)


end Gauge.Shot
end Critical.Shield.Method.Vary
