import FixedMass.PhysicalMarkedPointFlowCentered
import FixedMass.PhysicalMarkedPointUniform
import FixedMass.PhysicalMarkedTimeCentering

/-! The centered marked increment on each physical screening segment
retains its integrable squared scale ratio at the outer observation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3000 in
theorem exists_eLpNorm_physicalMarkedPointIncrement_centered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ T₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT₀ : 0 ≤ T₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n : ℕ},
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r₀ L z₀ a b T : ℝ} (hBinit : 0 ≤ Binit) (hε : 0 < ε) (hr₀ : 0 < r₀),
      1 ≤ L → 0 ≤ z₀ → z₀ ≤ z₁ → a ≤ b → b ≤ T → b-a ≤ Real.log (4/3) →
      let r := r₀*Real.exp T
      r ≤ 1/2 → 2*Real.pi*(r₀*Real.exp b) ≤ 1 → 4*(α*(r₀*Real.exp b)^2) ≤ 1 →
      ∀ (strength C₀ : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q+ε*φ.radius ≤ T₀*(r₀*Real.exp a) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBinit strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ ω ∂μ, ∀ s ∈ Icc a b,
        physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos s)) δ (U.operator ω)) →
      (∀ s ∈ Ioc a b, ∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ →
        μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos s))))
          (r₀*Real.exp s) z (ordinaryEffectivePath hm r₀ U.operator s) x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (y : UnitTorus) {p : ℕ}, 0 < p →
      let hOut := mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos T)))
      let J (s : ℝ) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
        effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω)
      let F (ω : Ω × (Fin n → UnitTorusCandidate)) := r^4*
        ((physicalHeatSmoothedKernel hOut (J b ω) (0,y)).re-(physicalHeatSmoothedKernel hOut (J a ω) (0,y)).re)
      eLpNorm (centeredKernelStatistic μ F) p μ ≤ ENNReal.ofReal
        ((∫ s in a..b,Real.exp (-(2*(T-s))))*(B*Real.sqrt p*(1+Real.log L)^4*(z₀+1/Real.sqrt L))) := by
  obtain ⟨B,hB,hMom⟩ := exists_eLpNorm_physicalMarkedPointFlow_centered (P := P) hm hδ hα hα' hc hA hz₁ hT₀
  refine ⟨B,hB,?_⟩
  intro n φ W Binit ε r₀ L z₀ a b T hBinit hε hr₀ hL hz₀ hzUp hab hbT hLen r hrHalf hπ hTime
    strength C₀ q hReach μ U hGap hTail y p hp hOut J F
  have hr : 0 < r := mul_pos hr₀ (Real.exp_pos _)
  letI : Fact (0 < (1:ℝ)/r) := ⟨one_div_pos.mpr hr⟩
  have hMon : Monotone (fun s : ℝ => r₀*Real.exp s) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hr₀.le
  obtain ⟨N,hN,hNlo,hNhi,hAt⟩ := exists_nonlinear_interval_grid hr₀ hα.le hab hLen
    ((hMon hbT).trans hrHalf) hπ hTime
  let G := physicalNormalizedMarkedPointFlow hm hr₀ hOut U r 0 y
  let C := B*Real.sqrt p*(1+Real.log L)^4*(z₀+1/Real.sqrt L)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨D,hD,hDb⟩ := exists_norm_physicalNormalizedMarkedPointFlow_le hm hδ hr₀ hOut U T
  have hGb : ∀ᵐ ω ∂μ, ∀ s ∈ Ioc a b, ‖G ω s‖ ≤ D := hGap.mono fun ω hω s hs =>
    hDb s (hs.2.trans hbT) ω (hω s ⟨hs.1.le,hs.2⟩) 0 y
  have hPoint (s : ℝ) (hs : s ∈ Ioc a b) : eLpNorm (centeredKernelStatistic μ (fun ω => G ω s)) p μ ≤
      ENNReal.ofReal (C*Real.exp (-(2*(T-s)))) := by
    let ρ := r₀*Real.exp s
    have hρ : 0 < ρ := mul_pos hr₀ (Real.exp_pos _)
    letI : Fact (0 < (1:ℝ)/ρ) := ⟨one_div_pos.mpr hρ⟩
    obtain ⟨hAt₀,hρb,hρHalf,hρπ,hρTime⟩ := hAt s hs
    have hNlo' : ρ/2 ≤ 1/(N:ℝ) := (div_le_div_of_nonneg_right hρb (by norm_num)).trans hNlo
    have hReach' : screeningScheduleInputReach q+ε*φ.radius ≤ T₀*ρ :=
      hReach.trans (mul_le_mul_of_nonneg_left (hMon hs.1.le) hT₀)
    have hGap' : ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator ω) :=
      hGap.mono fun ω hω => hω s ⟨hs.1.le,hs.2⟩
    have hEq := ordinaryEffectivePath_eq_at_logRadius hm hr₀ U.operator s
    have hTail' (x : UnitTorus) (z : ℝ) (hz : z ∈ Icc z₀ z₁) :
        μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hρ)) ρ z
          (fun ω => effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)) x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L*z^2))) := by
      simpa only [hEq] using hTail s hs x z hz
    have h := hMom hN φ W hBinit hε hr hρ hL hz₀ hzUp (hMon (hs.2.trans hbT)) hrHalf hρπ hρTime
      hNlo' hAt₀ strength C₀ q hReach' hGap' hTail' y hp
    have hG (ω : Ω × (Fin n → UnitTorusCandidate)) : G ω s =
        r^4*(physicalHeatSmoothedKernel hOut (physicalMarkedFlowOperator hm hρ U ω) (0,y)).re :=
      physicalNormalizedMarkedPointFlow_eq_at_logRadius hm hr₀ hOut U r 0 y ω s
    have hRatio : (ρ/r)^2 = Real.exp (-(2*(T-s))) := by
      dsimp only [ρ,r]
      rw [mul_div_mul_left _ _ hr₀.ne',← Real.exp_sub,← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hG]
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [hRatio]
    dsimp only [C]
    ring
  have h := eLpNorm_centered_interval_le_clock μ hab hbT hD hC G
    (measurable_physicalNormalizedMarkedPointFlow hm hr₀ hOut U r 0 y) hGb hp hPoint
  have hAE : (fun ω => ∫ s in a..b,G ω s) =ᵐ[μ] F := hGap.mono fun ω hω =>
    physicalNormalizedMarkedPointFlow_interval_eq_sub hm hr₀ hOut hab U r 0 y ω (fun s hs =>
      physicalScreeningGapAt_isUnit_cutoffGreenLog hm hδ hr₀ U ω s (hω s hs))
  have hCent : centeredKernelStatistic μ (fun ω => ∫ s in a..b,G ω s) =ᵐ[μ] centeredKernelStatistic μ F :=
    hAE.mono fun ω hω => by
      change (∫ s in a..b,G ω s) = F ω at hω
      rw [centeredKernelStatistic,centeredKernelStatistic,hω,integral_congr_ae hAE]
  exact (eLpNorm_congr_ae hCent).symm.trans_le h

end FixedMass
