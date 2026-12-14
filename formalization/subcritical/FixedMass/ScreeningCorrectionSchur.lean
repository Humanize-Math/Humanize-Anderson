import FixedMass.ScreeningCorrectionExponentialMoment
import FixedMass.ScreeningRareSupport

/-! Weighted Schur bounds for the physical free correction. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 750000

private theorem torus_integral_le_of_secondMoment {r B M : ℝ} (hr : 0 < r)
    (z : UnitTorus) (F : UnitTorus → ℝ) (hF : Continuous F)
    (hF₀ : ∀ x, 0 ≤ F x) (hB : 0 ≤ B)
    (hNear : ∀ x, F x ≤ B / r ^ 6)
    (hFar : (∫ x, F x * dist x z ^ 2) ≤ M) :
    (∫ x, F x) ≤ (16 * B + M) / r ^ 2 := by
  let μ : Measure UnitTorus := volume
  let E := Metric.closedBall z r
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  have hFᵢ : Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hM : Continuous (fun x : UnitTorus => F x * dist x z ^ 2) :=
    hF.mul ((continuous_dist.comp (continuous_id.prodMk continuous_const)).pow 2)
  have hMᵢ : Integrable (fun x : UnitTorus => F x * dist x z ^ 2) μ :=
    hM.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNear' : (∫ x in E, F x ∂μ) ≤ 16 * B / r ^ 2 := by
    have hVol : μ.real E ≤ (2 * r) ^ 4 := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (unitTorus_volume_closedBall_le z hr.le))
    have hLe : (∫ x in E, F x ∂μ) ≤ ∫ _ in E, B / r ^ 6 ∂μ :=
      integral_mono hFᵢ.integrableOn (integrable_const _) hNear
    rw [setIntegral_const, smul_eq_mul] at hLe
    refine (hLe.trans (mul_le_mul_of_nonneg_right hVol (by positivity))).trans_eq ?_
    field_simp [hr.ne']
    ring
  have hFar' : (∫ x in Eᶜ, F x ∂μ) ≤ M / r ^ 2 := by
    have hNorm : (∫ x in Eᶜ, F x ∂μ) ≤ ∫ x in Eᶜ, (F x * dist x z ^ 2) / r ^ 2 ∂μ := by
      apply setIntegral_mono_on hFᵢ.integrableOn (hMᵢ.div_const _).integrableOn hE.compl
      intro x hx
      have hR : r ≤ dist x z := le_of_lt (lt_of_not_ge (fun h => hx (Metric.mem_closedBall.mpr h)))
      exact (le_div_iff₀ (pow_pos hr 2)).2
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hR 2) (hF₀ x))
    rw [integral_div] at hNorm
    have hI : (∫ x in Eᶜ, F x * dist x z ^ 2 ∂μ) ≤ ∫ x, F x * dist x z ^ 2 ∂μ :=
      integral_mono_measure Measure.restrict_le_self
        (.of_forall fun x => mul_nonneg (hF₀ x) (sq_nonneg _)) hMᵢ
    exact hNorm.trans (div_le_div_of_nonneg_right (hI.trans hFar) (sq_nonneg r))
  rw [← integral_add_compl hE hFᵢ, add_div]
  exact add_le_add hNear' hFar'

/-- Row and column absolute integrals with a fixed exponential weight
are bounded by a constant times the inverse square of the radius. -/
theorem exists_freeCorrectionKernel_exponential_schur_bound {m : ℝ} (hm : 0 < m) :
    ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      (∀ x : UnitTorus, (∫ y : UnitTorus, ‖freeCorrectionKernel m (r ^ 2) (x,y)‖ *
        Real.exp (β * (dist x y / r))) ≤ C / r ^ 2) ∧
      (∀ y : UnitTorus, (∫ x : UnitTorus, ‖freeCorrectionKernel m (r ^ 2) (x,y)‖ *
        Real.exp (β * (dist x y / r))) ≤ C / r ^ 2) := by
  obtain ⟨B,γ,hB,hγ,hExp⟩ := exists_freeCorrectionKernel_exponential_bound hm
  obtain ⟨η,M,hη,hM,hMoment⟩ := exists_freeCorrectionKernel_exponential_secondMoment_bound hm
  let β := min γ η
  refine ⟨β, 16 * B + M, lt_min hγ hη, by positivity, ?_⟩
  intro r hr hr₁ hStep
  let K := freeCorrectionKernel m (r ^ 2)
  let F (z : UnitTorus × UnitTorus) := ‖K z‖ * Real.exp (β * (dist z.1 z.2 / r))
  let G (z : UnitTorus × UnitTorus) := ‖K z‖ * dist z.1 z.2 ^ 2 *
    Real.exp (η * (dist z.1 z.2 / r))
  have hK : Continuous K := continuous_freeCorrectionKernel hm (pow_pos hr 2)
  have hFc : Continuous F := hK.norm.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _)))
  have hGc : Continuous G := (hK.norm.mul (continuous_dist.pow 2)).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _)))
  have hF₀ (z : UnitTorus × UnitTorus) : 0 ≤ F z := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hF' (x y : UnitTorus) : F (x,y) ≤ B / r ^ 6 := by
    refine (mul_le_mul_of_nonneg_right (hExp hr hr₁ hStep x y) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← add_mul]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [min_le_left γ η]) (by positivity)))
  have hComp (x y : UnitTorus) : F (x,y) * dist x y ^ 2 ≤ G (x,y) := by
    dsimp only [F,G,Prod.fst,Prod.snd]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (min_le_right γ η) (by positivity))) (by positivity)
  obtain ⟨hRow,hCol⟩ := hMoment hr hr₁ hStep
  constructor
  · intro x
    let e : UnitTorus → UnitTorus × UnitTorus := fun y => (x,y)
    have he : Continuous e := continuous_const.prodMk continuous_id
    refine torus_integral_le_of_secondMoment hr x (F ∘ e) (hFc.comp he)
      (fun y => hF₀ (e y)) hB (hF' x) ?_
    have hFc' : Continuous (fun y : UnitTorus => F (e y) * dist y x ^ 2) :=
      (hFc.comp he).mul ((continuous_dist.comp (continuous_id.prodMk continuous_const)).pow 2)
    have hFi' : Integrable (fun y : UnitTorus => F (e y) * dist y x ^ 2) volume :=
      hFc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hGi : Integrable (G ∘ e) (volume : Measure UnitTorus) :=
      (hGc.comp he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (integral_mono hFi' hGi (fun y => by simpa only [e,Function.comp_apply,dist_comm y x] using hComp x y)).trans (hRow x)
  · intro y
    let e : UnitTorus → UnitTorus × UnitTorus := fun x => (x,y)
    have he : Continuous e := continuous_id.prodMk continuous_const
    refine torus_integral_le_of_secondMoment hr y (F ∘ e) (hFc.comp he)
      (fun x => hF₀ (e x)) hB (fun x => hF' x y) ?_
    have hFc' : Continuous (fun x : UnitTorus => F (e x) * dist x y ^ 2) :=
      (hFc.comp he).mul ((continuous_dist.comp (continuous_id.prodMk continuous_const)).pow 2)
    have hFi' : Integrable (fun x : UnitTorus => F (e x) * dist x y ^ 2) volume :=
      hFc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hGi : Integrable (G ∘ e) (volume : Measure UnitTorus) :=
      (hGc.comp he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (integral_mono hFi' hGi (fun x => hComp x y)).trans (hCol y)

end FixedMass
