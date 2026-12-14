import FixedMass.PhysicalMarkedProbeMass
import FixedMass.PhysicalMarkedWeightedMoments

/-! The inverse-fourth marked normalization is preserved when the
outer heat time increases and the inner kernel has exponential decay. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_integral_abs_physicalHeatSmoothedKernel_markedScale_resmooth_pow_le
    {α γ : ℝ} (hα : 0 < α) (hα' : 2*α < 1) (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {r ρ : ℝ}
      (hr : 0 < r) (hρ : 0 < ρ), ρ ≤ r → r ≤ 1/2 →
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω => V ω f)) →
      ∀ {D : ℝ}, 0 ≤ D → ∀ {p : ℕ}, 0 < p →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      (∀ x y, Integrable (fun ω => |ρ^4*(physicalHeatSmoothedKernel ht (V ω) (x,y)).re|^p) P ∧
        (∫ ω,|ρ^4*(physicalHeatSmoothedKernel ht (V ω) (x,y)).re|^p ∂P) ≤
          (D*Real.exp (-γ*(dist x y/ρ)))^p) →
      ∀ x y, let hOut := mul_pos hα (sq_pos_of_pos hr);
      Integrable (fun ω => |r^4*(physicalHeatSmoothedKernel hOut (V ω) (x,y)).re|^p) P ∧
        (∫ ω,|r^4*(physicalHeatSmoothedKernel hOut (V ω) (x,y)).re|^p ∂P) ≤ (B*D)^p := by
  obtain ⟨C,hC,hMass⟩ := exists_integral_physicalHeatProbe_exp_distance_le hα hα' hγ
  let B := max C 16
  have hB : 0 ≤ B := hC.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ r ρ hr hρ hρr hrHalf V hV D hD p hp ht hMom x y hOut
  let s := α*(r^2-ρ^2)
  have hs₀ : 0 ≤ s := mul_nonneg hα.le (sub_nonneg.mpr (pow_le_pow_left₀ hρ.le hρr 2))
  have htEq : s+α*ρ^2 = α*r^2 := by dsimp only [s]; ring
  let w (a : UnitTorus × UnitTorus) := Real.exp (-γ*(dist a.1 a.2/ρ))
  let E := (r/ρ)^4
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hExpr (ω : Ω) (a b : UnitTorus) :
      |r^4*(physicalHeatSmoothedKernel ht (V ω) (a,b)).re|^p =
        E^p*|ρ^4*(physicalHeatSmoothedKernel ht (V ω) (a,b)).re|^p := by
    rw [← mul_pow,← abs_of_nonneg hE,← abs_mul]
    congr 2
    dsimp only [E]
    field_simp [hρ.ne'] <;> ring
  have hLocal (a : UnitTorus × UnitTorus) :
      Integrable (fun ω => |r^4*(physicalHeatSmoothedKernel ht (V ω) a).re|^p) P ∧
        (∫ ω,|r^4*(physicalHeatSmoothedKernel ht (V ω) a).re|^p ∂P) ≤ (E*D*w a)^p := by
    rcases a with ⟨u,v⟩
    obtain ⟨hI,hLe⟩ := hMom u v
    refine ⟨(hI.const_mul (E^p)).congr (.of_forall fun ω => (hExpr ω u v).symm),?_⟩
    simp_rw [hExpr,integral_const_mul,mul_assoc E D,mul_pow E]
    exact mul_le_mul_of_nonneg_left hLe (pow_nonneg hE _)
  by_cases h : ρ ≤ r/2
  · have hs : 0 < s := mul_pos hα (sub_pos.mpr
      (pow_lt_pow_left₀ (lt_of_le_of_lt h (half_lt_self hr)) hρ.le (by decide)))
    let μx := physicalHeatProbeMeasure s x
    let μy := physicalHeatProbeMeasure s y
    letI : IsProbabilityMeasure μx := physicalHeatProbeMeasure_isProbability hs x
    letI : IsProbabilityMeasure μy := physicalHeatProbeMeasure_isProbability hs y
    let ν := μx.prod μy
    let F (ω : Ω) (a : UnitTorus × UnitTorus) := r^4*(physicalHeatSmoothedKernel ht (V ω) a).re
    have hFm : Measurable (uncurry F) := by
      have hK := measurable_physicalHeatKernelField ht V hV
      exact (Complex.continuous_re.measurable.comp (hK.comp measurable_swap)).const_mul _
    have hW : Continuous w := by unfold w; fun_prop
    have hWI : Integrable w ν := hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨hI,hLe⟩ := integral_abs_weighted_average_pow_le P ν F hFm w hW.measurable
      (fun _ => Real.exp_pos _) hWI (mul_nonneg hE hD) hp hLocal
    have hF (ω : Ω) : r^4*(physicalHeatSmoothedKernel hOut (V ω) (x,y)).re = ∫ a,F ω a ∂ν := by
      rw [← physicalHeatSmoothedKernel_congr_time (add_pos hs ht) hOut htEq,
        physicalHeatSmoothedKernel_integral_probeMeasure hs ht (V ω) x y]
      have hCI : Integrable (physicalHeatSmoothedKernel ht (V ω)) ν :=
        (continuous_physicalHeatSmoothedKernel ht (V ω)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change r^4*Complex.reCLM (∫ a, physicalHeatSmoothedKernel ht (V ω) a ∂ν) = _
      rw [← Complex.reCLM.integral_comp_comm hCI,← integral_const_mul]
      rfl
    simp_rw [hF]
    refine ⟨hI,hLe.trans (pow_le_pow_left₀
      (mul_nonneg (integral_nonneg (fun _ => Real.exp_nonneg _)) (mul_nonneg hE hD)) ?_ _)⟩
    calc
      _ ≤ C*(ρ/r)^4*(E*D) := mul_le_mul_of_nonneg_right (hMass hr hρ hrHalf h x y) (mul_nonneg hE hD)
      _ = C*D := by dsimp only [E]; field_simp [hr.ne',hρ.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hD
  · have hComp : E ≤ 16 := by
      have h₂ : r/ρ ≤ 2 := (div_le_iff₀ hρ).2 (by linarith only [lt_of_not_ge h])
      simpa only [show (2:ℝ)^4 = 16 by norm_num] using pow_le_pow_left₀ (div_nonneg hr.le hρ.le) h₂ 4
    have hBound (a b : UnitTorus) : Integrable (fun ω => |r^4*(physicalHeatSmoothedKernel ht (V ω) (a,b)).re|^p) P ∧
        (∫ ω,|r^4*(physicalHeatSmoothedKernel ht (V ω) (a,b)).re|^p ∂P) ≤ (B*D)^p := by
      obtain ⟨hI,hLe⟩ := hLocal (a,b)
      refine ⟨hI,hLe.trans (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hE hD) (Real.exp_nonneg _)) ?_ _)⟩
      have hw : w (a,b) ≤ 1 := Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (div_nonneg dist_nonneg hρ.le))
      exact (mul_le_of_le_one_right (mul_nonneg hE hD) hw).trans
        (mul_le_mul_of_nonneg_right (hComp.trans (le_max_right _ _)) hD)
    have hRes := integral_abs_physicalHeatSmoothedKernel_re_resmooth_pow_le hs₀ ht V hV (r^4) x y
      (mul_nonneg hB hD) hp hBound
    have hEq (ω : Ω) := physicalHeatSmoothedKernel_congr_time (add_pos_of_nonneg_of_pos hs₀ ht) hOut htEq (V ω) x y
    simpa only [hEq] using hRes

end FixedMass
