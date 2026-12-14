import FixedMass.PhysicalMarkedMesoscopicStartRate
import FixedMass.PhysicalOrdinaryHighZoomWindows
import FixedMass.PhysicalMarkedSameSampleLaw

/-! The marked mesoscopic start estimate is the centered fixed-heat
test on the actual reached sample and literal starting clock. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedReachedMesoUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarked_reached_mesoscopic_start
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α a B H rate d A z₁ strength J K : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (ha : 1 < a) (hH : 0 ≤ H) (hJ : 0 ≤ J) (hK : 0 < K)
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (head : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n)
    (L r₀ T ε clamp C₀ floor start stop : ℕ → ℝ)
    (hL₀ : ∀ n, 0 < L n) (hr₀ : ∀ n, 0 < r₀ n) (hL : Tendsto L atTop atTop)
    (hε : ∀ n, 0 < ε n) (hClamp : ∀ n, 0 ≤ clamp n)
    (w : ℕ → I → ℝ) (f k : ℕ → I → C(UnitTorus, ℝ)) :
    let c (i : ℕ) := (i:ℝ)*Real.log a
    let R n := r₀ n*Real.exp (T n)
    let ρ n := (L n)^(-20:ℝ)*R n
    let pref n := q n ∘ Fin.castLE (hHead n)
    let U n := clampedScreeningInitial (hClamp n) strength (ε n) (C₀ n)
      (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
    let M n := physicalScreeningProductLaw P (L n) (q n)
    let t (n : ℕ) (_ : I) := α*cutoffTime (r₀ n) (stop n)
    let ht (n : ℕ) (_ : I) := (mul_pos hα (cutoffTime_pos (hr₀ n) (stop n))).le
    let test n := physicalMixedHeatTensorFunctional (w n) (f n) (k n) (t n) (t n) (ht n) (ht n)
    let pStart n p := test n (effectiveMarked (cutoffGreenLog m hm (r₀ n) (start n))
      ((physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hHead n)).operator p))
    let ψ n := physicalResidualTensorTest (w n) (f n) (k n) (t n) (t n) (α*cutoffTime (r₀ n) (start n))
    (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
        rate d A (floor n) z₁ (T n) (U n) (q n)) →
    (∀ᶠ n in atTop, start n ∈ Icc (c (head n)) (if head n=N n then T n else c (head n+1)) ∧ start n ≤ stop n) →
    (∀ᶠ n in atTop, r₀ n*Real.exp (start n) = ρ n) →
    (∀ᶠ n in atTop, ∀ x y, ‖ψ n (x,y)‖ ≤ K/(R n)^4*coarsePolynomialWeight (R n) x) →
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      M n {p | E n < ‖centeredKernelStatistic (M n) (pStart n) p‖} ≤ ENNReal.ofReal (Real.exp (-(J*L n))) := by
  intro c R ρ pref U M t ht test pStart ψ hWin hStart hRho hΨ
  let ν n := physicalScreeningProductLaw P (L n) (pref n)
  let U₀ n := physicalScreeningOnProduct m hm (U n) (pref n)
  let hr n : 0 < R n := mul_pos (hr₀ n) (Real.exp_pos (T n))
  let hρ n : 0 < ρ n := mul_pos (Real.rpow_pos_of_pos (hL₀ n) _) (hr n)
  have hG : ∀ᶠ n in atTop, R n ≤ 1/2 ∧ 2*Real.pi*R n ≤ 1 ∧ 4*(α*(R n)^2) ≤ 1 ∧
      screeningScheduleInputReach (pref n)+ε n*φ.radius ≤ H*ρ n := by
    filter_upwards [hStart,hRho] with n hn hrn
    have h := hWin n
    refine ⟨h.radius_le_half,h.radius_periodic,h.heat_time_small,(h.input_reach _ (hHead n)).trans ?_⟩
    rw [← hrn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hn.1.1) (hr₀ n).le) hH
  have hGap : ∀ᶠ n in atTop, ∀ᵐ p ∂ν n, physicalScreeningGapAt m hm (hρ n) δ ((U₀ n).operator p) := by
    filter_upwards [hStart,hRho] with n hn hrn
    exact ae_physicalScreeningOnProduct_gap_of_valid hm (hρ n) (L n) (U n) (pref n) fun p =>
      (physicalScreeningGapAt_congr_radius hm hrn _).mp (hWin n |>.gap _ (hHead n) (start n) hn.1 p)
  obtain ⟨E,hE,hTail⟩ := exists_eventually_measure_physicalMarked_mesoscopic_state_tail (P := P)
    hm hδ hα hH hJ hK φ WN L R ε clamp C₀ hL₀ hL hr hε hClamp strength pref ψ hG hGap hΨ
  refine ⟨E,hE,?_⟩
  filter_upwards [hTail,hStart,hRho] with n hn hs hρeq
  let V := physicalMarkedStateCellPairing hm (hρ n) hα (U₀ n) (ψ n) univ
  let g := screeningPrefixView (Ω := Ω) (hHead n)
  have hg := measurePreserving_screeningPrefixView P (L n) (hHead n) (q n)
  have hV : Measurable V := measurable_physicalMarkedStateCellPairing hm (hρ n) hα (U₀ n) (ψ n) univ
  have hTime : cutoffTime (r₀ n) (start n) = (ρ n)^2 := by rw [cutoffTime_eq_logRadius_sq,hρeq]
  have hST (l : I) : α*(ρ n)^2 ≤ t n l := by
    rw [← hTime]
    exact mul_le_mul_of_nonneg_left (monotone_cutoffTime (r₀ n) hs.2) hα.le
  have hEq : pStart n = V ∘ g := by
    funext p
    have h := physicalMarkedStateCellPairing_residualTensor_univ_eq hm (hρ n) hα (U₀ n) (g p)
      (w n) (f n) (k n) (t n) (t n) hST hST
    have hRes : ψ n = physicalResidualTensorTest (w n) (f n) (k n) (t n) (t n) (α*(ρ n)^2) := by
      simp only [ψ,hTime]
    rw [← hRes] at h
    have hGreen := cutoffGreenLog_eq_of_radius hm (hr₀ n) (hρ n) hρeq.symm
    simpa only [pStart,test,V,ψ,Function.comp_apply,hGreen,physicalScreeningOnSchedulePrefix_operator] using h.symm
  have hCent (p) : centeredKernelStatistic (M n) (pStart n) p = centeredKernelStatistic (ν n) V (g p) := by
    rw [hEq,centeredKernelStatistic_comp_measurePreserving hg V hV p]
  have hMeas : MeasurableSet {p | E n < |centeredKernelStatistic (ν n) V p|} :=
    measurableSet_lt measurable_const (hV.sub_const _).abs
  have hSet : {p | E n < ‖centeredKernelStatistic (M n) (pStart n) p‖} =
      g ⁻¹' {p | E n < |centeredKernelStatistic (ν n) V p|} := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_preimage,hCent,Real.norm_eq_abs]
  rw [hSet,hg.measure_preimage hMeas.nullMeasurableSet]
  exact hn

end FixedMass
