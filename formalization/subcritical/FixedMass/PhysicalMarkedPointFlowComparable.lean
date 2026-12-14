import FixedMass.PhysicalMarkedCenteredLp

/-! No spatial averaging is needed at comparable source and observation
radii. The actual centered marked source still obeys the same gain. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_eLpNorm_physicalMarkedPointFlow_comparable
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {L ρ r z₀ : ℝ} [Fact (0 < (1 : ℝ)/ρ)],
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ∀ (hρ : 0 < ρ) (hr : 0 < r),
      ρ ≤ r → r ≤ 2*ρ → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator ω)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let V := fun ω ↦ effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → μ (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (x y : UnitTorus) (p : ℕ), 0 < p →
      let hOut := mul_pos hα (sq_pos_of_pos hr)
      let F (ω : Ω) := r^4*(physicalHeatSmoothedKernel hOut (physicalMarkedFlowOperator hm hρ U ω) (x,y)).re
      eLpNorm (centeredKernelStatistic μ F) p μ ≤
        ENNReal.ofReal (B*(ρ/r)^2*Real.sqrt p*(z₀+1/Real.sqrt L)) := by
  obtain ⟨B,C,hB,hC,hMom⟩ := exists_integral_abs_physicalMarkedPointFlow_pow_le hm hδ hα hα' hc hA hz₁
  refine ⟨128*B*max C 1,by positivity,?_⟩
  intro Ω _ μ _ L ρ r z₀ _ hL hz₀ hzUpper hρ hr hρr hrρ hHalf hπ hTime U hGap ht V hTail x y p hp hOut F
  have hθ : α*ρ^2 ≤ α*r^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρr 2) hα.le
  let D := physicalMarkedFlowOperator hm hρ U
  let X (ω : Ω) := ρ^4*(physicalHeatSmoothedKernel hOut (D ω) (x,y)).re
  let b := B*(z₀+C*Real.sqrt p/Real.sqrt L)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hD (f : UnitTorusL2) : Measurable (fun ω => D ω f) := measurable_physicalMarkedFlowOperator_apply hm hρ U f
  have hPair : Measurable (fun ω : Ω => ((x,y),ω)) := measurable_const.prodMk measurable_id
  have hX : Measurable X := (Complex.continuous_re.measurable.comp
    ((measurable_physicalHeatKernelField hOut D hD).comp hPair)).const_mul _
  have hMor (p : ℕ) (hp : 0 < p) : Integrable (fun ω => |X ω|^p) μ ∧
      (∫ ω,|X ω|^p ∂μ) ≤ (B*(z₀+C*Real.sqrt p/Real.sqrt L))^p :=
    hMom μ hL hz₀ hzUpper hρ hHalf hπ hTime hθ U hGap hTail x y p hp
  have hM₀ := hMor 1 zero_lt_one
  have hp₁ : (1:ℝ) ≤ Real.sqrt p := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ (p:ℝ) by exact_mod_cast hp)
  have hMean : (∫ ω,|X ω| ∂μ) ≤ b := by
    refine (by simpa only [pow_one,Nat.cast_one,Real.sqrt_one,mul_one] using hM₀.2 : _ ≤ B*(z₀+C/Real.sqrt L)).trans ?_
    dsimp only [b]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hC.le hp₁) (Real.sqrt_nonneg _)) _) hB
  have hXc := eLpNorm_centeredKernelStatistic_le_of_integral_moments hX hb
    (by simpa only [pow_one] using hM₀.1) hMean hp (hMor p hp).1 (hMor p hp).2
  let a := (r/ρ)^4
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hF : F = a • X := by
    funext ω
    dsimp only [F,a,X,Pi.smul_apply,smul_eq_mul]
    field_simp [hρ.ne'] <;> ring
  have hCenter : centeredKernelStatistic μ F = a • centeredKernelStatistic μ X := by
    funext ω
    simp only [centeredKernelStatistic,hF,Pi.smul_apply,smul_eq_mul,integral_const_mul,mul_sub]
  rw [hCenter,eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg ha]
  refine ((mul_le_mul_left' hXc _).trans_eq (ENNReal.ofReal_mul ha).symm).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have ha₁ : a ≤ 16 := by
    dsimp only [a]
    have h := pow_le_pow_left₀ (div_nonneg hr.le hρ.le) ((div_le_iff₀ hρ).2 hrρ) 4
    norm_num at h
    exact h
  have hq : (1:ℝ)/2 ≤ ρ/r := (le_div_iff₀ hr).2 (by linarith only [hrρ])
  have hq' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hq 2
  have ha₂ : a ≤ 64*(ρ/r)^2 := by nlinarith only [ha₁,hq']
  have hb₂ : b ≤ B*max C 1*Real.sqrt p*(z₀+1/Real.sqrt L) := by
    dsimp only [b]
    have h₁ : 1 ≤ max C 1*Real.sqrt p :=
      (le_max_right C 1).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_right C 1)) hp₁)
    have h₂ : z₀ ≤ max C 1*Real.sqrt p*z₀ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ hz₀
    have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1)
      (Real.sqrt_nonneg (p:ℝ))) (Real.sqrt_nonneg L)
    exact (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hB).trans_eq (by ring)
  exact (mul_le_mul ha₂ (mul_le_mul_of_nonneg_left hb₂ (by norm_num))
    (mul_nonneg (by norm_num) hb) (by positivity)).trans_eq (by ring)

end FixedMass
