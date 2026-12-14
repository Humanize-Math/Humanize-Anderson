import FixedMass.PhysicalCoarsePointTensorUnit
import FixedMass.PhysicalNonlinearPointResmoothing
import FixedMass.PhysicalHeatKernelSpatialDecay
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Removing the spatial cutoff from the weighted point test has
exponentially small error under the screened gap. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem integral_physicalHeatProbeMeasure_prod {s : ℝ} (x y : UnitTorus)
    (f : UnitTorus × UnitTorus → ℝ) :
    (∫ p, f p ∂(physicalHeatProbeMeasure s x).prod (physicalHeatProbeMeasure s y)) =
      ∫ p, compactTorusHeat4 1 s (x-p.1)*compactTorusHeat4 1 s (y-p.2)*f p
        ∂(volume : Measure UnitTorus).prod volume := by
  let g (z : UnitTorus) (w : UnitTorus) := compactTorusHeat4 1 s (z-w)
  let F (z : UnitTorus) (w : UnitTorus) := ENNReal.ofReal (g z w)
  have hF (z : UnitTorus) : Measurable (F z) :=
    ((compactTorusHeat4_measurable 1 s).comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hNon (z w : UnitTorus) : 0 ≤ g z w := periodHeat4Real_nonneg _ _ _
  have hD : Measurable (fun p : UnitTorus × UnitTorus ↦ F x p.1*F y p.2) :=
    ((hF x).comp measurable_fst).mul ((hF y).comp measurable_snd)
  change (∫ p, f p ∂((volume : Measure UnitTorus).withDensity (F x)).prod
     ((volume : Measure UnitTorus).withDensity (F y))) = _
  rw [prod_withDensity (hF x) (hF y),
    integral_withDensity_eq_integral_toReal_smul hD
      (ae_of_all _ fun p ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) f]
  simp only [F,g,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hNon _ _),smul_eq_mul]

set_option maxHeartbeats 1600000 in
theorem exists_abs_physicalClippedPointHeatTensor_error {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r ρ s : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hs : 0 < s),
      ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω), physicalScreeningGapAt m hm hρ δ (U.operator ω) →
      ∀ y : UnitTorus,
        let ψ := physicalClippedPointHeatTensor hr hs hs y
        let A := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
        let V (p : Ω) := effectivePotential A (U.operator p)
        let ht := mul_pos hα (sq_pos_of_pos hρ)
        |r^6*(1+‖y‖/r)^16*(physicalHeatSmoothedKernel
          (add_pos (mul_pos (sq_pos_of_pos hr) hs) ht) (V ω) (0,y)).re -
          physicalFullKernelCellPairing ht V ψ univ ω| ≤
          B*(1+‖y‖/r)^16*(r/ρ)^6*Real.exp (-γ*(r/ρ)) := by
  obtain ⟨B,γ,hB,hγ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  refine ⟨B,γ,hB,hγ,?_⟩
  intro Ω _ r ρ s hr hρ hs hρ₁ hπ hTime U ω hGap y ψ A V ht
  let u := r^2*s
  let hu : 0 < u := mul_pos (sq_pos_of_pos hr) hs
  let Z := physicalHeatSmoothedKernel ht (V ω)
  let M := (physicalHeatProbeMeasure u (0:UnitTorus)).prod (physicalHeatProbeMeasure u y)
  let I := r^6*(1+‖y‖/r)^16
  let χ (p : UnitTorus × UnitTorus) := max 0 (min 1 (2-dist p.1 p.2/r))
  have hI : 0 ≤ I := by dsimp only [I]; positivity
  letI : IsProbabilityMeasure (physicalHeatProbeMeasure u (0:UnitTorus)) := physicalHeatProbeMeasure_isProbability hu _
  letI : IsProbabilityMeasure (physicalHeatProbeMeasure u y) := physicalHeatProbeMeasure_isProbability hu _
  have hZ : Continuous Z := continuous_physicalHeatSmoothedKernel ht (V ω)
  have hχ : Continuous χ := continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_dist.div_const r)))
  have hZr : Continuous (fun p ↦ (Z p).re) := Complex.continuous_re.comp hZ
  have hχ₀ (p : UnitTorus × UnitTorus) : 0 ≤ χ p := le_max_left _ _
  have hχ₁ (p : UnitTorus × UnitTorus) : χ p ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hLeft : I*(physicalHeatSmoothedKernel (add_pos hu ht) (V ω) (0,y)).re = ∫ p, I*(Z p).re ∂M := by
    rw [physicalHeatSmoothedKernel_integral_probeMeasure hu ht (V ω) 0 y]
    have hZint : Integrable Z M := hZ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change I*Complex.reCLM (∫ p, Z p ∂M) = _
    rw [← Complex.reCLM.integral_comp_comm hZint,← integral_const_mul]
    rfl
  have hRight : physicalFullKernelCellPairing ht V ψ univ ω = ∫ p, I*(Z p).re*χ p ∂M := by
    rw [physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ]
    change _ = ∫ p, I*(Z p).re*χ p ∂(physicalHeatProbeMeasure u (0:UnitTorus)).prod (physicalHeatProbeMeasure u y)
    rw [integral_physicalHeatProbeMeasure_prod]
    apply integral_congr_ae
    exact ae_of_all _ fun p ↦ by
      change I*compactTorusHeat4 1 u (0-p.1)*compactTorusHeat4 1 u (y-p.2)*χ p*(Z p).re =
        compactTorusHeat4 1 u (0-p.1)*compactTorusHeat4 1 u (y-p.2)*(I*(Z p).re*χ p)
      ac_rfl
  rw [hLeft,hRight,← integral_sub
    ((continuous_const.mul hZr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((continuous_const.mul hZr).mul hχ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  let E := B*ρ⁻¹^6*Real.exp (-γ*(r/ρ))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hBnd (p : UnitTorus × UnitTorus) : ‖I*(Z p).re-I*(Z p).re*χ p‖ ≤ I*E := by
    by_cases h : dist p.1 p.2 ≤ r
    · have hχ' : χ p = 1 := by
        dsimp only [χ]
        rw [min_eq_left (by linarith only [(div_le_one hr).2 h]),
          max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
      rw [hχ',mul_one,sub_self,norm_zero]
      positivity
    · have hD : r/ρ ≤ dist p.1 p.2/ρ := div_le_div_of_nonneg_right (le_of_not_ge h) hρ.le
      have hEx : Real.exp (-γ*(dist p.1 p.2/ρ)) ≤ Real.exp (-γ*(r/ρ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr hγ.le))
      have hNorm : ‖Z p‖ ≤ E :=
        (hDecay hρ hρ₁ hπ hTime U ω hGap p.1 p.2).trans (mul_le_mul_of_nonneg_left hEx (by positivity))
      rw [show I*(Z p).re-I*(Z p).re*χ p = (I*(Z p).re)*(1-χ p) by ring,norm_mul,norm_mul,
        Real.norm_of_nonneg hI,Real.norm_of_nonneg (sub_nonneg.mpr (hχ₁ p)),
        Real.norm_eq_abs ((Z p).re)]
      refine (mul_le_of_le_one_right (by positivity) (sub_le_self _ (hχ₀ p))).trans ?_
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hNorm) hI
  have hInt := norm_integral_le_of_norm_le_const (μ := M)
    (f := fun p ↦ I*(Z p).re-I*(Z p).re*χ p) (ae_of_all _ hBnd)
  refine (by simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using hInt :
    |∫ p, I*(Z p).re-I*(Z p).re*χ p ∂M| ≤ I*E).trans_eq ?_
  dsimp only [I,E]
  rw [show (r/ρ)^6 = r^6*ρ⁻¹^6 by rw [div_eq_mul_inv,mul_pow]]
  ac_rfl

end FixedMass
