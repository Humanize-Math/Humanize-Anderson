import Critical.JointHighProbe
import Critical.JointHighMatrix
import FixedMass.RareRayleighLimitPairings

/-! Exact resolvent reading, including the anisotropic correction, and
the real chart pairing for the observation-scaled inverse. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point.High
open Modes Mass

variable {w τ : ℝ} (hw : 0 < w) (hτ : 0 < τ)

def scaled (w : ℝ) (R : UnitTorusOperator) : UnitTorusOperator := ((w^2)⁻¹:ℝ) • R

def realize (hw : 0 < w) (z : UnitTorus) (A : UnitTorusOperator) : Inverse :=
  (frame hw z).comp ((A.restrictScalars ℝ).comp (frame hw z).adjoint)

theorem realize_le (z : UnitTorus) (A : UnitTorusOperator) :
    ‖realize hw z A‖ ≤ ‖A‖ := by
  have hc : ‖frame hw z‖ ≤ 1 := @chart_norm z w⁻¹ ⟨inv_pos.mpr hw⟩
  have ha : ‖(frame hw z).adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hc
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul hc (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans_eq (mul_one _)

theorem realize_pair (z : UnitTorus) (A : UnitTorusOperator)
    (u v : UnitTorusL2) (hu : unitTorusL2Conjugation u = u)
    (hv : unitTorusL2Conjugation v = v) :
    ⟪frame hw z u,realize hw z A (frame hw z v)⟫_ℝ = ⟪u,A v⟫_ℝ := by
  change ⟪frame hw z u,frame hw z (A ((frame hw z).adjoint (frame hw z v)))⟫_ℝ = _
  letI : Fact (0 < w⁻¹) := ⟨inv_pos.mpr hw⟩
  rw [frame,chart_exact _ _ hv,chart_inner _ _ hu,real_pair]

set_option maxHeartbeats 130000 in
theorem exact_reading {a : RealAxis.HeatSymbol} {R V S : UnitTorusOperator}
    (hs : green a (w^2)*S = cutoffGreen 1 (w^2) zero_lt_one (sq_pos_of_pos hw))
    (hr : R - green a (w^2) = green a (w^2)*V*green a (w^2)) (u v : UnitTorus) :
    w^6 * (physicalHeatSmoothedKernel (mul_pos (sq_pos_of_pos hw) hτ) V (u,v)).re =
      ⟪S (cutoff hw hτ u),scaled w R (S (cutoff hw hτ v))⟫_ℝ -
      ⟪S (cutoff hw hτ u),heat hw hτ v⟫_ℝ := by
  let ht := mul_pos (sq_pos_of_pos hw) hτ
  let f (z : UnitTorus) := S (rarePhysicalCutoffHeatProbe zero_lt_one (sq_pos_of_pos hw) ht z)
  have he (z) : green a (w^2) (f z) = physicalHeatVector ht z := by
    have h := DFunLike.congr_fun hs (rarePhysicalCutoffHeatProbe zero_lt_one (sq_pos_of_pos hw) ht z)
    rw [ContinuousLinearMap.mul_apply,cutoffGreen_rarePhysicalCutoffHeatProbe] at h
    exact h
  have hi : physicalHeatSmoothedKernel ht V (u,v) =
      ⟪f u,R (f v)⟫_ℂ - ⟪f u,physicalHeatVector ht v⟫_ℂ := by
    have h := DFunLike.congr_fun hr (f v)
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,he v] at h
    rw [← inner_sub_right,h,← green_symm a (sq_pos_of_pos hw),he u]
    rfl
  have hf (z) : S (cutoff hw hτ z) = ((w^4:ℝ):ℂ) • f z := by rw [cutoff,map_smul]
  have hf' : scaled w R (((w^4:ℝ):ℂ) • f v) = ((w^2:ℝ):ℂ) • R (f v) := by
    change (((w^2)⁻¹:ℝ):ℂ) • R (((w^4:ℝ):ℂ) • f v) = _
    rw [map_smul,smul_smul,← Complex.ofReal_mul,show (w^2)⁻¹*w^4 = w^2 by field_simp; ring]
  rw [hf,hf,hf',hi,Complex.sub_re,real_pair,real_pair,heat,inner_smul_left,
    inner_smul_left,inner_smul_right,inner_smul_right,Complex.conj_ofReal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end Point.High
end Critical.Shield.Alarm
