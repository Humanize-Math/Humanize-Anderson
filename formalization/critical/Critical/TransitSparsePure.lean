import Critical.TransitSparseLeg
import Critical.TransitPointThreshold

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparsePureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Sparse
open Backheat

/-- Return through the two deterministic reference terms, with every binary
insertion kept out of this vector. -/
def smooth : UnitTorusOperator :=
  1 - (a.a.L a.s - b.a.L b.s)*a.G z

def pure (T : UnitTorusOperator) :=
  (((a.base^2)⁻¹*b.base^2:ℝ):ℂ) • ((smooth a b z).adjoint * (T * smooth a b z))

theorem prepare {C : ℝ} (ha : b.S/16 < a.S/16)
    (x : UnitTorus) (hC : ‖physicalHeatVector (L := 1) (sub_pos.mpr ha) x‖ ≤ C) :
    Prefilter (warm_pos b.positive) (prepSize a b 0 C) 0
      (smooth a b z (physicalHeatVector (warm_pos a.positive) x)) := by
  let f := physicalHeatVector (L := 1) (warm_pos a.positive) x
  have hh : f = torusFourierHeat _ (warm_pos b.positive).le
      (physicalHeatVector (sub_pos.mpr ha) x) := by
    rw [physicalHeatVector_add (warm_pos b.positive) (sub_pos.mpr ha)]
    unfold f
    congr 1
    ring
  have hf : Prefilter (warm_pos b.positive) C 0 f := ⟨_,hC,by rw [← hh,sub_self,norm_zero]⟩
  have hg : ‖a.G z f‖ ≤ columnSize a C := by
    have hu : ‖f‖ ≤ C := by
      rw [hh]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _))).trans hC
    exact ((a.G z).le_opNorm _).trans (mul_le_mul (show ‖a.G z‖ ≤ a.S/δ from
      (a.solve z).choose_spec.2) hu (norm_nonneg _) (div_nonneg a.positive.le a.pos.le))
  rw [smooth,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply]
  exact (hf.sub ((corr_prefilter a _ ha.le hg).sub
    (corr_prefilter b _ le_rfl hg))).mono (by unfold prepSize; exact le_of_eq (by ring))
      (by exact le_of_eq (by ring))

def coefficient (C : ℝ) :=
  initialWeight a b (prepSize a b 0 C) / a.S^3

theorem smooth_bound {C : ℝ} (ha : b.S/16 < a.S/16)
    (hC : ∀ x : UnitTorus, ‖physicalHeatVector (L := 1) (sub_pos.mpr ha) x‖ ≤ C)
    (T : UnitTorusOperator) :
    sizeKernel a (pure a b z T) ≤ coefficient a b C *
      Real.sqrt (energy (warm_pos b.positive) T) := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  refine (integral_mono (sizeKernel_cost a _) (integrable_const
    (coefficient a b C * Real.sqrt (energy (warm_pos b.positive) T))) (fun x => ?_)).trans_eq
    (by simp)
  have he := (prepare a b z ha _ (hC x.1)).bound (prepare a b z ha _ (hC x.2)) T
  rw [zero_mul,mul_zero,add_zero] at he
  rw [physicalHeatSmoothedKernel,pure,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  have h := a.positive
  unfold coefficient initialWeight
  rw [div_mul_eq_mul_div,eq_div_iff (pow_pos h 3).ne']
  ring

variable {μ : Measure Y} [IsFiniteMeasure μ] {T : Y → UnitTorusOperator}
theorem energy_paid (hμ : μ.real univ ≤ 1) {C D : ℝ} (hd : 0 ≤ D)
    (he : Cost μ (fun z => b.S^6 * energy (warm_pos b.positive) (T z)) D) :
    Paid μ (fun z => coefficient a b C*Real.sqrt (energy (warm_pos b.positive) (T z)))
      (coefficient a b C * (D/b.S^3)) := by
  have ha := a.positive
  have hb := b.positive
  have hh : 0 ≤ coefficient a b C := by unfold coefficient initialWeight; positivity
  have hF : ∀ z, 0 ≤ energy (warm_pos b.positive) (T z) :=
    fun z => integral_nonneg (fun _ => sq_nonneg _)
  have hp := he.1.const_mul (b.S^6)⁻¹
  simp only [← mul_assoc,inv_mul_cancel₀ (pow_pos hb 6).ne',one_mul] at hp
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hp.aestronglyMeasurable
  refine Paid.sq hμ (by positivity) (hm.const_mul (coefficient a b C)) (fun _ => by positivity) ?_
  simp_rw [mul_pow,Real.sq_sqrt (hF _)]
  refine ⟨hp.const_mul _,?_⟩
  rw [integral_const_mul,mul_pow,div_pow,← pow_mul]
  have hg := he.2
  rw [integral_const_mul] at hg
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).mpr hg) (sq_nonneg _)

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
