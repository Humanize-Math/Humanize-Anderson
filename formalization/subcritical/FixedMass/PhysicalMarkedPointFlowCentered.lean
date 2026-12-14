import FixedMass.PhysicalMarkedPointFlowSmall
import FixedMass.PhysicalMarkedPointFlowComparable

/-! The centered actual marked flow insertion obeys the `(ρ/r)^2`
pointwise Lp estimate throughout the range of source radii. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_eLpNorm_physicalMarkedPointFlow_centered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ T : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N n : ℕ}, 0 < N →
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r ρ L z₀ : ℝ} [Fact (0 < (1 : ℝ)/ρ)] [Fact (0 < (1 : ℝ)/r)]
      (hBinit : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r) (hρ : 0 < ρ),
      1 ≤ L → 0 ≤ z₀ → z₀ ≤ z₁ → ρ ≤ r → r ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ ρ →
      ∀ (strength C₀ : ℝ) (q : Fin n → ScreeningRadius), screeningScheduleInputReach q+ε*φ.radius ≤ T*ρ →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBinit strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator p)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
      let V := fun p ↦ effectivePotential K (U.operator p)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → μ (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (y : UnitTorus) {p : ℕ}, 0 < p →
      let hOut := mul_pos hα (sq_pos_of_pos hr)
      let F (ω : Ω × (Fin n → UnitTorusCandidate)) :=
        r^4*(physicalHeatSmoothedKernel hOut (physicalMarkedFlowOperator hm hρ U ω) (0,y)).re
      eLpNorm (centeredKernelStatistic μ F) p μ ≤
        ENNReal.ofReal (B*(ρ/r)^2*Real.sqrt p*(1+Real.log L)^4*(z₀+1/Real.sqrt L)) := by
  obtain ⟨B₀,γ,hB₀,hγ,hSmall⟩ := exists_eLpNorm_physicalMarkedPointFlow_small_radius (P := P) hm hδ hα hα' hc hA hz₁ hT
  obtain ⟨B₁,hB₁,hLarge⟩ := exists_eLpNorm_physicalMarkedPointFlow_comparable hm hδ hα hα' hc hA hz₁
  let C := (2+γ⁻¹)^4+1
  let B := max (B₀*C) B₁
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hB : 0 ≤ B := hB₁.trans (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  intro N n hN φ W Binit ε r ρ L z₀ _ _ hBinit hε hr hρ hL hz₀ hzUpper hρr hrHalf hπ hTime
    hNlo hNhi strength C₀ q hReach μ U hGap ht K V hTail y p hp hOut F
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let g := z₀+1/Real.sqrt L
  let a := (ρ/r)^2*Real.sqrt p
  let b := (1+Real.log L)^4
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hLog := Real.log_nonneg hL
  have hb : 1 ≤ b := by
    simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (le_add_of_nonneg_right hLog) 4)
  by_cases h : ρ ≤ r/2
  · let n₀ := 1+Real.log L/γ
    have hn₀ : 1 ≤ n₀ := le_add_of_nonneg_right (div_nonneg hLog hγ.le)
    have hN₀ : (1+n₀)^4 ≤ (2+γ⁻¹)^4*b := by
      have h := mul_nonneg (inv_nonneg.mpr hγ.le) hLog
      have hBase : 1+n₀ ≤ (2+γ⁻¹)*(1+Real.log L) := by
        dsimp only [n₀]
        rw [div_eq_mul_inv]
        nlinarith only [h,hLog,inv_nonneg.mpr hγ.le]
      exact (pow_le_pow_left₀ (by positivity) hBase 4).trans_eq (mul_pow _ _ _)
    have hExp : Real.exp (-(γ*n₀)) ≤ 1/Real.sqrt L := by
      have hEq : -(γ*n₀) = -γ-Real.log L := by
        dsimp only [n₀]
        field_simp [hγ.ne'] <;> ring
      rw [hEq,Real.exp_sub,Real.exp_log hL₀]
      have hE := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hγ.le)
      have hSQ : Real.sqrt L ≤ L := by
        calc
          _ ≤ Real.sqrt (L^2) := Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg hL₀.le (sub_nonneg.mpr hL)])
          _ = L := Real.sqrt_sq hL₀.le
      exact (div_le_div_of_nonneg_right hE hL₀.le).trans (div_le_div_of_nonneg_left zero_le_one
        (Real.sqrt_pos.2 hL₀) hSQ)
    have hSum : (1+n₀)^4*g+Real.exp (-(γ*n₀)) ≤ C*(b*g) := by
      have h1 := mul_le_mul_of_nonneg_right hN₀ hg
      have h2 := hExp.trans ((le_add_of_nonneg_left hz₀).trans (le_mul_of_one_le_left hg hb))
      dsimp only [C]
      nlinarith only [h1,h2]
    have hNorm := hSmall hN φ W hBinit hε hr hρ hL₀ hz₀ hzUpper h hrHalf hπ hTime hNlo hNhi
      strength C₀ q hReach hGap hTail y n₀ hn₀ hp
    refine hNorm.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = (B₀*a)*((1+n₀)^4*g+Real.exp (-(γ*n₀))) := by dsimp only [a,g]; ring
      _ ≤ (B₀*a)*(C*(b*g)) := mul_le_mul_of_nonneg_left hSum (mul_nonneg hB₀ ha)
      _ = (B₀*C)*a*b*g := by ring
      _ ≤ B*a*b*g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ha) (zero_le_one.trans hb)) hg
      _ = _ := by dsimp only [a,b,g]; ring
  · have hr₂ : r ≤ 2*ρ := by have := lt_of_not_ge h; linarith
    have hNorm := hLarge μ hL₀ hz₀ hzUpper hρ hr hρr hr₂ (hρr.trans hrHalf) hπ hTime U hGap hTail 0 y p hp
    refine hNorm.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = B₁*a*g := by dsimp only [a,g]; ring
      _ ≤ B*a*g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ha) hg
      _ ≤ B*a*b*g := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hB ha) hb) hg
      _ = _ := by dsimp only [a,b,g]; ring

end FixedMass
