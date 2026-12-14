import FixedMass.PhysicalMarkedWeightedCumulant
import FixedMass.PhysicalMarkedPointStationarity

/-! The improved marked hierarchy from the centered marked point moment
and the ordinary rough event at its own, possibly smaller, threshold. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3000 in
theorem exists_physicalMarkedCumulantNorm_polylog_of_centered_point_and_rough
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A c strength B : ℝ} {k k₀ k₁ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hc : 0 < c)
    (hStr : 0 < strength) (hB : 0 ≤ B) (hk : 0 < k) (hk₀ : 1 ≤ k₀) (hk₁ : k₀ ≤ k₁)
    (e : Fin (k+1) × Bool ≃ Fin ((2*k+1)+1)) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      L₀ ≤ L → r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q+ε*φ.radius ≤ A*r →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V p := effectivePotential K (U.operator p)
      let J p := effectiveMarked K (U.operator p)
      let F := fun (i : Fin (k+1)) p => if i=0 then J p else V p
      let z₀ := roughThreshold strength L k₀
      let z₁ := roughThreshold strength L k₁
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      (∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z₀ V x)ᶜ ≤ ENNReal.ofReal (Real.exp (-(c*L*z₀^2)))) →
      (∀ y : UnitTorus, eLpNorm (centeredKernelStatistic μ
        (fun ω => r^4*(physicalHeatSmoothedKernel ht (J ω) (0,y)).re)) (k+1) μ ≤ ENNReal.ofReal (B*(2*z₁))) →
      markedCumulantNorm k r (physicalRelativeCumulant μ ht F e) ≤
        C*(1+Real.log L)^((k+1)*k₁+4*(2*k+1)+8)*(strength*L^(-1/2:ℝ))^(k+1) := by
  obtain ⟨L₀,hL₀,hRough⟩ := exists_screenedRoughKernelSupremum_moment_uniform hm hδ hα hc hStr hk₀
    (Nat.succ_pos k)
  have hB' : 0 ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
  obtain ⟨C,hC,hCumulant⟩ := exists_physicalMarkedCumulantNorm_polylog_of_centered_moments
    (P := P) (k₀ := k₁) hm hδ hα hA hStr hB' hk e
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε r L hCl hε hr hL hr₁ hπ hTime counterterm q hReach
    μ U K ht V J F z₀ z₁ hGap hTail hMarked
  have hL₁ := hL₀.trans hL
  have hlog := Real.log_nonneg hL₁
  have hBase : 0 ≤ strength*L^(-1/2:ℝ) := mul_nonneg hStr.le (Real.rpow_nonneg (by positivity) _)
  have hz₀ : 0 ≤ z₀ := by dsimp only [z₀,roughThreshold]; positivity
  have hz₁ : 0 ≤ z₁ := by dsimp only [z₁,roughThreshold]; positivity
  have hZ : z₀ ≤ z₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hk₁) hBase
  have hMo (x : UnitTorus) := hRough μ hL hr hr₁ hπ hTime U hGap hTail x
  refine hCumulant φ W hCl hε hr hL₁ hr₁ hπ hTime counterterm q hReach hGap ?_
  intro i x y
  have hCast : (↑k:ℝ≥0∞)+1 = ((k+1:ℕ):ℝ≥0∞) := by norm_cast
  rw [hCast]
  by_cases hi : i=0
  · simp only [hi,decide_true,if_true]
    rw [show scaledScreenedKernelSlot hm hr hα true U = scaledMarkedKernelSlot hm hr hα U by rfl]
    have hRe := eLpNorm_scaledMarkedKernelSlot_centered_eq_real μ hm hδ hr hα U hGap x y (k+1)
    have hTr := eLpNorm_physicalMarkedPoint_centered_translate ht φ W m (r^2) hm (pow_pos hr 2)
      hCl hε strength counterterm L q 0 (y-x) x r (k+1)
    have hY : (fun ω => (scaledMarkedKernelSlot hm hr hα U x y ω).re) =
        (fun ω => r^4*(physicalHeatSmoothedKernel ht (J ω) (x,y)).re) := by
      funext ω
      rw [scaledMarkedKernelSlot,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hEq : x+(y-x)=y := by abel
    simp only [add_zero,hEq] at hTr
    rw [hRe,hY,hTr]
    rw [← hCast]
    refine (hMarked (y-x)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · simp only [hi,decide_false,if_false,sub_zero]
    let Z (p : Ω × (Fin n → UnitTorusCandidate)) := physicalHeatSmoothedKernel ht (V p) (x,y)
    have hN := physicalHeatSmoothedKernel_eLpNorm_le_of_rough_moment μ ht hr (show 0 ≤ 2*z₀ by positivity)
      V x y (Nat.succ_pos k) (hMo x).1 (hMo x).2
    have hEq : scaledScreenedKernelSlot hm hr hα false U x y = (↑(r^6):ℂ) • Z := rfl
    rw [hEq,eLpNorm_const_smul,← ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hr.le 6)]
    refine (mul_le_mul_left' hN _).trans ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 6)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_mul]
    exact (mul_le_mul_of_nonneg_left hZ (by norm_num)).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))

end FixedMass
