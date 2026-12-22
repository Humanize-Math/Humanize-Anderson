import Critical.TransitSparseSize
import Critical.TransitSparseCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseLegInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Sparse

local notation "ν₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
variable {n : ℕ} (E : Fin n → Set UnitTorus) (hE : ∀ i, MeasurableSet (E i))
variable (Φ : UnitTorusOperator) (Q : C(UnitTorus,ℝ))

/-- The factor on either side of one insertion is measured cell by cell. -/
def leg (i : Fin n) (x : UnitTorus) :=
  ‖proj E hE i (Φ (a.G z (physicalHeatVector (warm_pos a.positive) x)))‖

theorem leg_cont (i : Fin n) : Continuous (leg a z E hE Φ i) := by
  exact ((proj E hE i).continuous.comp
    (Φ.continuous.comp ((a.G z).continuous.comp (continuous_physicalHeatVector _)))).norm

def bump (M t : ℝ) :=
  ((-(a.base^2)⁻¹:ℝ):ℂ) •
    (a.G z * (Screen.correction M t Φ (Screen.multiplication Q) * a.G z))

def toll (M t : ℝ) (i : Fin n) :=
  (a.base^2)⁻¹*(M/t)*‖restricted E hE Q i‖ *
    (∫ x, leg a z E hE Φ i x ∂(volume : Measure UnitTorus))^2

theorem toll_nn {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t) (i : Fin n) :
    0 ≤ toll a z E hE Φ Q M t i := by
  unfold toll
  positivity

theorem kernel {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t)
    (hc : ∀ x, ∃! i, x ∈ E i) (x : UnitTorus × UnitTorus) :
    ‖physicalHeatSmoothedKernel (warm_pos a.positive) (bump a z Φ Q M t) x‖ ≤
      ∑ i, (a.base^2)⁻¹*(M/t)*‖restricted E hE Q i‖ *
        (leg a z E hE Φ i x.1 * leg a z E hE Φ i x.2) := by
  rw [physicalHeatSmoothedKernel,bump,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,inner_smul_right,
    ← green_symm,Screen.correction,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (split E hE Q hc _ _) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold leg; ring

theorem size {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t) (hc : ∀ x, ∃! i, x ∈ E i) :
    sizeKernel a (bump a z Φ Q M t) ≤ ∑ i, toll a z E hE Φ Q M t i := by
  let c i := (a.base^2)⁻¹*(M/t)*‖restricted E hE Q i‖
  let f := leg a z E hE Φ
  let g (i : Fin n) (x : UnitTorus × UnitTorus) := c i * (f i x.1 * f i x.2)
  have hg (i : Fin n) : Integrable (g i) (ν₂) := by
    have hu : Continuous (f i) := leg_cont a z E hE Φ i
    exact (continuous_const.mul ((hu.comp continuous_fst).mul (hu.comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono (sizeKernel_cost a _) (integrable_finset_sum _ (fun i _ => hg i))
    (kernel a z E hE Φ Q hm ht hc)).trans_eq ?_
  rw [integral_finset_sum _ (fun i _ => hg i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold g
  rw [integral_const_mul,integral_prod_mul (f i) (f i),← sq]
  rfl

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
