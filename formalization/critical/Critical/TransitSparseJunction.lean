import Critical.TransitSparseUnwind

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseJunctionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def side (T : UnitTorusOperator) (i : Fin n) (x : UnitTorus) :=
  ‖proj E hE i (Φ (T (physicalHeatVector (warm_pos a.positive) x)))‖

theorem side_cont (T : UnitTorusOperator) (i : Fin n) : Continuous (side a E hE Φ T i) :=
  ((proj E hE i).continuous.comp
    (Φ.continuous.comp (T.continuous.comp (continuous_physicalHeatVector _)))).norm

def turn (M t : ℝ) (L R : UnitTorusOperator) (i : Fin n) :=
  ((a.base^2)⁻¹*b.base^2)*(M/t)*‖restricted E hE Q i‖ *
    ((∫ x, side a E hE Φ L i x ∂(volume : Measure UnitTorus)) *
      ∫ x, side a E hE Φ R i x ∂(volume : Measure UnitTorus))

theorem turn_nn {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t) (L R : UnitTorusOperator) (i : Fin n) :
    0 ≤ turn a b E hE Φ Q M t L R i :=
  mul_nonneg (by positivity)
    (mul_nonneg (integral_nonneg (fun _ => norm_nonneg _))
      (integral_nonneg (fun _ => norm_nonneg _)))

theorem turn_kernel {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t)
    (hc : ∀ x, ∃! i, x ∈ E i) (L R : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    ‖physicalHeatSmoothedKernel (warm_pos a.positive)
      (mixed a b L (Screen.correction M t Φ (Screen.multiplication Q)) R) x‖ ≤
      ∑ i, ((a.base^2)⁻¹*b.base^2)*(M/t)*‖restricted E hE Q i‖ *
        (side a E hE Φ L i x.1 * side a E hE Φ R i x.2) := by
  rw [physicalHeatSmoothedKernel,mixed,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right,Screen.correction,ContinuousLinearMap.smul_apply,
    inner_smul_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (split E hE Q hc _ _) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold side; ring

theorem turn_size {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t) (hc : ∀ x, ∃! i, x ∈ E i)
    (L R : UnitTorusOperator) :
    sizeKernel a (mixed a b L (Screen.correction M t Φ (Screen.multiplication Q)) R) ≤
      ∑ i, turn a b E hE Φ Q M t L R i := by
  let c i := ((a.base^2)⁻¹*b.base^2)*(M/t)*‖restricted E hE Q i‖
  let f := side a E hE Φ
  let g (i : Fin n) (x : UnitTorus × UnitTorus) := c i * (f L i x.1 * f R i x.2)
  have hg (i : Fin n) : Integrable (g i) (ν₂) := by
    have hu (D) : Continuous (f D i) := side_cont a E hE Φ D i
    exact (continuous_const.mul (((hu L).comp continuous_fst).mul
      ((hu R).comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono (sizeKernel_cost a _) (integrable_finset_sum _ (fun i _ => hg i))
    (turn_kernel a b E hE Φ Q hm ht hc L R)).trans_eq ?_
  rw [integral_finset_sum _ (fun i _ => hg i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold g
  rw [integral_const_mul,integral_prod_mul (f L i) (f R i)]
  rfl

def fee (M t : ℝ) (T : UnitTorusOperator) (i : Fin n) :=
    turn a b E hE Φ Q M t (a.G z) (T * pull a b z) i +
    turn a b E hE Φ Q M t (T.adjoint * smooth a b z) (a.G z) i

theorem fee_nn {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t) (T : UnitTorusOperator) (i : Fin n) :
    0 ≤ fee a b z E hE Φ Q M t T i :=
  add_nonneg (turn_nn a b E hE Φ Q hm ht _ _ i) (turn_nn a b E hE Φ Q hm ht _ _ i)

theorem fee_size {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t) (hc : ∀ x, ∃! i, x ∈ E i)
    (T : UnitTorusOperator) :
    sizeKernel a (cross a b z T (Screen.correction M t Φ (Screen.multiplication Q))) ≤
      ∑ i, fee a b z E hE Φ Q M t T i := by
  unfold cross fee
  rw [Finset.sum_add_distrib]
  exact (sizeKernel_add _ _ _).trans (add_le_add (turn_size a b E hE Φ Q hm ht hc _ _)
    (turn_size a b E hE Φ Q hm ht hc _ _))

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
