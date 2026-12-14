import FixedMass.PhysicalMarkedReachedMesoscopic
import FixedMass.PhysicalMarkedReachedMicroscopic
import FixedMass.PhysicalRareGeometricStart
import FixedMass.PhysicalSmallThresholdGeometricWindows

/-! Either physical starting scale gives the required vanishing
centered tensor tail on the same reached product law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedReachedStartUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarked_reachedStart_tensor_tail
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c a B H rate d A z₁ strength J K Aclip : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) (ha : 1 < a) (hH : 0 ≤ H)
    (hJ : 0 < J) (hK : 0 < K) (hAclip : 0 ≤ Aclip) (hStrength : 0 < strength)
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (head : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n)
    (T ε clamp C₀ floor stop : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1) (hClamp : ∀ n, 0 ≤ clamp n)
    (w : ℕ → I → ℝ) (f k : ℕ → I → C(UnitTorus, ℝ)) :
    let L (n : ℕ) := logCutoff (ε n)
    let r₀ (n : ℕ) := c*ε n
    let hr₀ n := mul_pos hc (hε n)
    let clock (i : ℕ) := (i:ℝ)*Real.log a
    let R n := r₀ n*Real.exp (T n)
    let start n := max 0 (T n-20*Real.log (L n))
    let U n := clampedScreeningInitial (hClamp n) strength (ε n) (C₀ n)
      (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
    let M n := physicalScreeningProductLaw P (L n) (q n)
    let t (n : ℕ) (_ : I) := α*cutoffTime (r₀ n) (stop n)
    let ht (n : ℕ) (_ : I) := (mul_pos hα (cutoffTime_pos (hr₀ n) (stop n))).le
    let test n := physicalMixedHeatTensorFunctional (w n) (f n) (k n) (t n) (t n) (ht n) (ht n)
    let pStart n p := test n (effectiveMarked (cutoffGreenLog m hm (r₀ n) (start n))
      ((physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hHead n)).operator p))
    let ψ n := physicalResidualTensorTest (w n) (f n) (k n) (t n) (t n) (α*cutoffTime (r₀ n) (start n))
    Tendsto ε atTop cutoffFilter → Tendsto (fun n => r₀ n/R n) atTop (𝓝 (0:ℝ)) →
    (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
        rate d A (floor n) z₁ (T n) (U n) (q n)) →
    (∀ᶠ n in atTop, start n ∈ Icc (clock (head n)) (if head n=N n then T n else clock (head n+1)) ∧ start n ≤ stop n) →
    ((∀ᶠ n in atTop, r₀ n*Real.exp (start n) = (L n)^(-20:ℝ)*R n) ∨
      (∀ᶠ n in atTop, head n=0 ∧ start n=0)) →
    (∀ᶠ n in atTop, clamp n*c^2 ≤ 1/8 ∧
      |C₀ n| * (r₀ n)^2 ≤ 1/8 ∧ |C₀ n| * (r₀ n)^2 ≤ Aclip*coupling strength (ε n)^2) →
    (∀ᶠ n in atTop, ∀ x y, ‖ψ n (x,y)‖ ≤ K/(R n)^4*coarsePolynomialWeight (R n) x) →
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      M n {p | E n < ‖centeredKernelStatistic (M n) (pStart n) p‖} ≤ ENNReal.ofReal (Real.exp (-(J*L n))) := by
  intro L r₀ hr₀ clock R start U M t ht test pStart ψ hCutoff hRel hWin hStart hMode hClip hΨ
  have hL : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp hCutoff
  have hL₀ (n : ℕ) : 0 < L n := logCutoff_pos (hε n) (hε₁ n)
  rcases hMode with hMeso | hMicro
  · exact exists_physicalMarked_reached_mesoscopic_start hm hδ hα ha hH hJ.le hK φ WN q head hHead
      L r₀ T ε clamp C₀ floor start stop hL₀ hr₀ hL hε hClamp w f k hWin hStart hMeso hΨ
  · have hR (n : ℕ) : 0 < R n := mul_pos (hr₀ n) (Real.exp_pos (T n))
    have hPos : Tendsto (fun n => r₀ n/R n) atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hRel (.of_forall fun n => div_pos (hr₀ n) (hR n))
    have hT (n : ℕ) : 0 ≤ T n :=
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos ha).le).trans (hWin n).clock_lower
    have hStartLow := eventually_physicalRare_relative_start_log_bound L r₀ T hL₀ hr₀ hL (.of_forall hT)
    have hLo : ∀ᶠ n in atTop, (L n)^(-(20:ℝ)) ≤ r₀ n/R n := by
      filter_upwards [hStartLow,hMicro] with n hn hm
      have h := hn.2.1
      change (L n)^(-(20:ℝ)) ≤ r₀ n*Real.exp (start n)/R n at h
      simpa only [hm.2,Real.exp_zero,mul_one] using h
    have hClear : ∀ᶠ n in atTop, ε n*(2*(φ.radius+3)) < 1 := by
      have h : Tendsto (fun n => ε n*(2*(φ.radius+3))) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_nhds_of_tendsto_nhdsWithin hCutoff).mul_const (2*(φ.radius+3))
      exact h.eventually_lt_const zero_lt_one
    have hGeo : ∀ᶠ n in atTop, ε n < 1 ∧ ε n*(2*(φ.radius+3)) < 1 ∧ clamp n*c^2 ≤ 1/8 ∧
        |C₀ n| * (r₀ n)^2 ≤ 1/8 ∧ |C₀ n| * (r₀ n)^2 ≤ Aclip*coupling strength (ε n)^2 ∧
        r₀ n ≤ R n ∧ r₀ n ≤ 1/2 ∧ 2*Real.pi*(r₀ n) ≤ 1 ∧ 4*(α*(r₀ n)^2) ≤ 1 := by
      filter_upwards [hClear,hClip] with n h hn
      have hRlo : r₀ n ≤ R n := le_mul_of_one_le_right (hr₀ n).le (Real.one_le_exp_iff.mpr (hT n))
      have W := hWin n
      exact ⟨hε₁ n,h,hn.1,hn.2.1,hn.2.2,hRlo,hRlo.trans W.radius_le_half,
        (mul_le_mul_of_nonneg_left hRlo (by positivity)).trans W.radius_periodic,
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr₀ n).le hRlo 2)
          hα.le) (by norm_num)).trans W.heat_time_small⟩
    have hStop : ∀ᶠ n in atTop, 0 ≤ stop n := by
      filter_upwards [hStart,hMicro] with n hn hm
      simpa only [hm.2] using hn.2
    have hPsi₀ : ∀ᶠ n in atTop, ∀ x y,
        ‖physicalResidualTensorTest (w n) (f n) (k n) (t n) (t n) (α*(r₀ n)^2) (x,y)‖ ≤
          K/(R n)^4*coarsePolynomialWeight (R n) x := by
      filter_upwards [hΨ,hMicro] with n hn hm
      simpa only [ψ,hm.2,cutoffTime_eq_logRadius_sq,Real.exp_zero,mul_one] using hn
    obtain ⟨E,hE,hTail⟩ := exists_physicalMarked_reached_microscopic_start hm hδ hδsmall hα hc hJ hK
      hAclip hStrength φ WN q ε R clamp C₀ stop hε hR hClamp w f k hL hPos hLo hGeo hStop hPsi₀
    refine ⟨E,hE,?_⟩
    filter_upwards [hTail,hMicro] with n hn hn₀
    have hOp := physicalScreeningOnSchedulePrefix_congr_index m hm (U n) (q n)
      (hHead n) (Nat.zero_le (N n)) hn₀.1
    simpa only [pStart,hn₀.2,hOp] using hn

end FixedMass
