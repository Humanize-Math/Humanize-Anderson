import Critical.JointCellSingle
import FixedMass.PhysicalNonlinearPointTest

/-! Move the remaining endpoint heat to a test function and absorb
the relative displacement at the prescribed height. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source

open Function

variable {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
  {R t z K : ℝ}

def halfTime (R : ℝ) := 1/16*R^2/2

theorem halfTime_pos (hr : 0 < R) : 0 < halfTime R := by unfold halfTime; positivity

def residualTest (hr : 0 < R) (t z : ℝ) (v : UnitTorus) : OffBall.Test :=
  ((1+‖v‖/R)/(1+|Real.log z|))^16 • physicalResidualTensorTest
    (fun _ : Unit => R^6) (fun _ => unitTorusRealHeatBump (halfTime_pos hr) 0)
    (fun _ => unitTorusRealHeatBump (halfTime_pos hr) v)
    (fun _ => halfTime R) (fun _ => halfTime R) t

theorem residual_bound (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R t z : ℝ} (hr : 0 < R), R ≤ 1 → 0 < t → t ≤ halfTime R →
      ∀ v : UnitTorus, ‖v‖/R ≤ K*(1+|Real.log z|) → ∀ u w,
        ‖residualTest hr t z v (u,w)‖ ≤ (C/R^2)*coarsePolynomialWeight R u := by
  obtain ⟨B,hB,h⟩ := exists_physicalEarlyPointResidualTest_weighted_bound
    (by norm_num : (0:ℝ) < 1/16)
  refine ⟨(1+K)^16*B,by positivity,?_⟩
  intro R t z hr hu ht hf v hv u w
  letI : Fact (0 < 1/R) := ⟨by positivity⟩
  have hp : 2*Real.sqrt (1/16) ≤ 1/R := by
    refine le_trans ?_ ((one_le_div hr).mpr hu)
    rw [← le_div_iff₀' (by norm_num : (0:ℝ)<2)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hx : (1+‖v‖/R)/(1+|Real.log z|) ≤ 1+K := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hv,abs_nonneg (Real.log z)]
  rw [residualTest,ContinuousMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (by positivity : 0 ≤ ((1+‖v‖/R)/(1+|Real.log z|))^16)]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hx 16) (h hr hp ht.le hf u w v)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem residual_observed (μ : Measure Z) (V : Z → UnitTorusOperator) (hr : 0 < R)
    (ht : 0 < t) (hf : t ≤ halfTime R) {s : ℝ} (hs : 0 < s) (he : s = R^2/16)
    (v : UnitTorus) (z : ℝ) :
    Source.observed μ id (Source.raw ht ∘ V) (residualTest hr t z v) =
      fun ω => Point.linear μ V hs R 0 v ω / (1 + |Real.log z|)^16 := by
  let κ := halfTime R
  let hκ : 0 < κ := halfTime_pos hr
  let F := physicalResidualTensorTest (fun _ : Unit => R^6)
    (fun _ => unitTorusRealHeatBump hκ 0) (fun _ => unitTorusRealHeatBump hκ v)
    (fun _ => κ) (fun _ => κ) t
  let H := ((1+‖v‖/R)/(1+|Real.log z|))^16
  have haux (ω : Z) : physicalFullKernelCellPairing ht V F univ ω =
      R^6*(physicalHeatSmoothedKernel hs (V ω) (0,v)).re := by
    unfold F
    rw [physicalFullKernelCellPairing_residualTensor_eq_operator ht _ _ _ _ _ _
      (fun _ => hf) (fun _ => hf),Fintype.sum_unique]
    simp only [unitCoarseTestL2_unitTorusRealHeatBump]
    have ha : κ + κ = s := by unfold κ halfTime; rw [he]; ring
    rw [← physicalHeatSmoothedKernel_congr_time (add_pos hκ hκ) hs ha,
      physicalHeatSmoothedKernel,physicalHeatVector_add hκ hκ,physicalHeatVector_add hκ hκ]
  have h₀ : physicalKernelSourceCellPairing (joint ((Source.raw ht ∘ V) ∘ id))
      (residualTest hr t z v) univ =
      fun ω => Point.eval hs R 0 v (V ω) / (1+|Real.log z|)^16 := by
    funext ω
    change physicalFullKernelCellPairing ht V (H • F) univ ω = _
    have h₁ : physicalFullKernelCellPairing ht V (H • F) univ ω =
        H*physicalFullKernelCellPairing ht V F univ ω := by
      unfold physicalFullKernelCellPairing
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun _ => ?_)
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
    rw [h₁,haux,Point.eval,dist_zero_left]
    unfold H
    rw [div_pow]
    ring
  rw [Source.observed,h₀]
  funext ω
  simp only [Point.linear,centeredKernelStatistic,comp_apply,integral_div]
  ring

end PointCut
end Critical.Shield.Method
