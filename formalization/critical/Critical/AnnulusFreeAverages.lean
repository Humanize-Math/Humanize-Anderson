import Critical.AnnulusFreeCalibration

/-! Localising the whole scalar derivative and the whole signal incurs
separate errors. The factor counting cells is removed before bounding
either error, by applying the unweighted Wiener identity in each cell. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Response
open MeasureTheory
set_option maxHeartbeats 370000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {F : Ω → ℝ} {D : Ω → E →L[ℝ] ℝ}

variable (b : Response μ n E)

def derivative (z : Ω) : E →L[ℝ] ℝ := scale n • ∑ i, b.D i z

def vector (z : Ω) : E := scale n • ∑ i, b.primitive i z

theorem derivative_apply (z : Ω) (v : E) :
    b.derivative z v = scale n * ∑ i, b.D i z v := by
  simp only [derivative,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul]

theorem vector_apply (z : Ω) (L : E →L[ℝ] ℝ) :
    L (b.vector z) = scale n * ∑ i, L (b.primitive i z) := by
  simp only [vector,map_smul,map_sum,smul_eq_mul]

theorem scalar_apply (z : Ω) : b.derivative z (b.vector z) =
    scale n ^ 2 * ∑ i, ∑ j, b.D j z (b.primitive i z) := by
  rw [b.vector_apply]
  simp only [b.derivative_apply,← Finset.mul_sum,sq,mul_assoc]

theorem integrable_scalar :
    Integrable (fun z => b.derivative z (b.vector z)) μ := by
  simp_rw [b.scalar_apply]
  exact (integrable_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => b.primitive_int i j))).const_mul _

theorem integrable_constant :
    Integrable (fun z => b.derivative z (b.constantMode)) μ := by
  simp only [b.derivative_apply,constantMode,map_smul,map_sum,smul_eq_mul]
  exact (integrable_finset_sum _ (fun j _ => (integrable_finset_sum _
    (fun i _ => b.constant_int i j)).const_mul _)).const_mul _

structure Identities (b : Response μ n E) (F : Ω → ℝ) (D : Ω → E →L[ℝ] ℝ) : Prop where
  response : ∀ i, Integrable (fun z => D z (b.primitive i z)) μ
  signal : ∀ i, Integrable (fun z => b.Y i z * F z) μ
  identity : ∀ i, (∫ z, D z (b.primitive i z) ∂μ) = ∫ z, b.Y i z * F z ∂μ

variable {b}

namespace Identities

variable (p : b.Identities F D)

include p

theorem full_response :
    Integrable (fun z => D z (b.vector z)) μ := by
  simp_rw [b.vector_apply]
  exact (integrable_finset_sum _ (fun i _ => p.response i)).const_mul _

theorem full_signal :
    Integrable (fun z => total b.Y z * F z) μ := by
  simp only [total,mul_assoc,Finset.sum_mul]
  exact (integrable_finset_sum _ (fun i _ => p.signal i)).const_mul _

theorem full_integral :
    (∫ z, D z (b.vector z) ∂μ) = ∫ z, total b.Y z * F z ∂μ := by
  simp only [b.vector_apply,total,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_const_mul,integral_finset_sum _ (fun i _ => p.response i),
    integral_finset_sum _ (fun i _ => p.signal i)]
  simp_rw [p.identity]

theorem paired_bound {Y : Ω → ℝ} {m ε : ℝ}
    (hi : Integrable (fun z => Y z * F z) μ)
    (hu : (∫ z, |(b.derivative z - D z) (b.vector z)| ∂μ) ≤ ε/4)
    (hs : (∫ z, |(total b.Y z - Y z) * F z| ∂μ) ≤ ε/4)
    (hm : m = 2 * ∫ z, Y z * F z ∂μ) : |b.variation-m| ≤ ε := by
  have h₁ : |(∫ z, b.derivative z (b.vector z) ∂μ) -
      ∫ z, D z (b.vector z) ∂μ| ≤ ε/4 := by
    rw [← integral_sub b.integrable_scalar p.full_response]
    refine abs_integral_le_integral_abs.trans ?_
    simpa only [ContinuousLinearMap.sub_apply] using hu
  have h₂ : |(∫ z, total b.Y z * F z ∂μ) -
      ∫ z, Y z * F z ∂μ| ≤ ε/4 := by
    rw [← integral_sub p.full_signal hi]
    refine abs_integral_le_integral_abs.trans ?_
    simpa only [sub_mul] using hs
  rw [p.full_integral] at h₁
  rw [variation,hm]
  simp_rw [← b.scalar_apply]
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx := abs_sub_le (∫ z, b.derivative z (b.vector z) ∂μ)
    (∫ z, total b.Y z * F z ∂μ) (∫ z, Y z * F z ∂μ)
  linarith only [hx,h₁,h₂]

end Identities

theorem slope_bound {b : Response μ n E} {d₀ ε : ℝ}
    (hi : Integrable (fun z => D z b.constantMode) μ)
    (hu : (∫ z, |(b.derivative z - D z) b.constantMode| ∂μ) ≤ ε)
    (hd : d₀ = ∫ z, D z b.constantMode ∂μ) : |b.slope-d₀| ≤ ε := by
  rw [slope,hd]
  simp_rw [← b.derivative_apply]
  rw [← integral_sub b.integrable_constant hi]
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [ContinuousLinearMap.sub_apply] using hu

end Critical.Tangent.FreeSum.Response
