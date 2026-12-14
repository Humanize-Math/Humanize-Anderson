import FixedMass.PhysicalSmallThresholdCovariance
import FixedMass.PhysicalSmallThresholdPointIdentities
import FixedMass.PhysicalSmallThresholdWeakCutoff
import FixedMass.PhysicalOrdinaryReachedWindow
import FixedMass.PhysicalMeanPieceContinuity

/-! The screened linear estimate reads the exact covariance, input
reach, and rough bound at the early physical cutoff. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem eventually_physicalScreenedLinear_reached_data
    {I : Type*} {l : Filter I} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α c A d a B H rate z₁ strength C₀ K : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hc : 0 < c) (hA : 0 ≤ A) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hH : 0 ≤ H) (hstrength : 0 < strength) (hK : 1 ≤ K) (k₀ : ℕ)
    (ε u counterterm : I → ℝ) (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i < 1)
    (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop) (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius) :
    let L (i : I) := logCutoff (ε i)
    let r₀ (i : I) := c*ε i
    let hr₀ (i : I) := mul_pos hc (hε i)
    let r (i : I) (v : ℝ) := r₀ i*Real.exp v
    let R (i : I) := r i (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let ρ (i : I) := (L i)^(-(20:ℝ))*R i
    let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (logCutoff_pos (hε i) (hε₁ i)) _) (hR i)
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start (i : I) := max 0 (u i-20*Real.log (L i))
    let ℓ (i : I) := screeningClockPrefixIndex t (N i) (start i)
    let hℓ (i : I) := screeningClockPrefixIndex_le t (N i) (start i)
    let qₛ (i : I) := q i ∘ Fin.castLE (hℓ i)
    let μₛ (i : I) := physicalScreeningProductLaw P (L i) (qₛ i)
    let Xₛ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (qₛ i)).operator (start i)
    let Vₛ (i : I) := effectivePotential (cutoffGreen m ((ρ i)^2) hm (pow_pos (hρ i) 2)) ∘
      (physicalScreeningOnProduct m hm (U i) (qₛ i)).operator
    let Kₛ (i : I) p := kernelPair (Vₛ i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      rate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, PhysicalOrdinaryPastRough P hm (hr₀ i) hα (L i) a rate 1 (ζ i) z₁ (U i) (q i)) →
    (∀ᶠ i in l, K*ζ i ≤ z₁ ∧ 0 ≤ u i-20*Real.log (L i)) →
    (∀ᶠ i in l, ‖(L i:ℂ)*physicalArityFullMass (μₛ i)
      (mul_pos hα (sq_pos_of_pos (mul_pos (hr₀ i) (Real.exp_pos (start i))))) (Xₛ i) 2‖ ≤ C₀) →
    ∀ᶠ i in l, screeningScheduleInputReach (qₛ i)+ε i*φ.radius ≤ H*ρ i ∧
      (∀ᵐ p ∂(μₛ i), physicalScreeningGapAt m hm (hρ i) δ ((physicalScreeningOnProduct m hm (U i) (qₛ i)).operator p)) ∧
      (∀ᵐ p ∂(μ i), physicalScreeningGapAt m hm (hR i) δ ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)) ∧
      (∀ x : UnitTorus,
        (μₛ i) (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hρ i))) (ρ i) (ζ i) (Vₛ i) x)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(rate*L i*(ζ i)^2)))) ∧
      ‖(L i:ℂ)*physicalTestedCovariance (μₛ i) (Kₛ i) (Kₛ i)‖ ≤ C₀ := by
  intro L r₀ hr₀ r R hR ρ hρ ζ U μ t start ℓ hℓ qₛ μₛ Xₛ Vₛ Kₛ hWin hPast hData hMass
  filter_upwards [hWin,hPast,hData,hMass,hL.eventually_ge_atTop (2:ℝ)] with i hW hP hD hM hLi
  obtain ⟨_,_,_,_,_,hsWin,_,_,hS,_⟩ := physicalSmallThresholdClocks_bounds ha hLi (hr₀ i)
    hW.clock_lower hW.clock_upper
  have hrStart : r i (start i) = ρ i := (hS hD.2).2
  have hSplit := hD.2.trans (physicalNonlinearPoint_screened_initialClock_le_split hLi)
  have hℓ' : ℓ i < N i := (physicalSmallThreshold_midpoint_idx_lt ha ha' hLi (hr₀ i)
    hW.clock_lower hW.clock_upper hSplit).1
  have hStart : start i ∈ Icc (t (ℓ i)) (if ℓ i=N i then u i else t (ℓ i+1)) :=
    ⟨hsWin.1,hsWin.2.trans_eq (if_neg hℓ'.ne).symm⟩
  have hGapₛ (p) : physicalScreeningGapAt m hm (hρ i) δ ((physicalScreeningValidOnProduct hm (U i) (qₛ i)).operator p) :=
    (physicalScreeningGapAt_congr_radius hm hrStart _).mp (hW.gap (ℓ i) (hℓ i) (start i) hStart p)
  have hGapRawₛ := physicalScreeningGapAt_raw_ae_of_valid (P := P) (L i) m hm (qₛ i) (U i) (hρ i) hGapₛ
  have hGapRaw : ∀ᵐ p ∂(μ i), physicalScreeningGapAt m hm (hR i) δ
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p) := by
    refine physicalScreeningGapAt_raw_ae_of_valid (P := P) (L i) m hm (q i) (U i) (hR i) ?_
    have hQ : q i ∘ Fin.castLE (le_refl (N i)) = q i := funext fun p ↦ congrArg (q i) (Fin.ext rfl)
    have h := hW.gap (N i) le_rfl (u i) ⟨hW.clock_lower,(le_refl _).trans_eq (if_pos rfl).symm⟩
    rwa [hQ] at h
  have hReach : screeningScheduleInputReach (qₛ i)+ε i*φ.radius ≤ H*ρ i := by
    have hm' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsWin.1) (hr₀ i).le
    exact (hW.input_reach (ℓ i) (hℓ i)).trans
      (mul_le_mul_of_nonneg_left (hm'.trans_eq hrStart) hH)
  let hrₛ := mul_pos (hr₀ i) (Real.exp_pos (start i))
  refine ⟨hReach,hGapRawₛ,hGapRaw,?_,?_⟩
  · intro x
    have h := measure_physicalRoughKernelBad_eq_origin_tail φ W hm (hr₀ i) hα hA (hε i)
      strength (counterterm i) (L i) (qₛ i) (start i) (ζ i) x
    have hV : Xₛ i = effectivePotential (cutoffGreen m ((r i (start i))^2) hm (pow_pos hrₛ 2)) ∘
        (physicalScreeningOnProduct m hm (U i) (qₛ i)).operator :=
      ordinaryEffectivePath_eq_atRadius hm (hr₀ i) hrₛ _ _ (mul_comm _ _)
    have hSet : physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hrₛ)) (r i (start i)) (ζ i) (Xₛ i) x =
        physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hρ i))) (ρ i) (ζ i) (Vₛ i) x :=
      (congrArg (fun A ↦ physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hrₛ)) (r i (start i)) (ζ i) A x) hV).trans
        (physicalRoughKernelGood_effective_eq_of_radius_eq_at_point hm hα hrₛ (hρ i) hrStart
          (physicalScreeningOnProduct m hm (U i) (qₛ i)) (ζ i) x)
    refine ((congrArg (fun s ↦ (μₛ i) sᶜ) hSet).symm.trans h).trans_le ?_
    apply ENNReal.ofReal_le_ofReal
    have hζ : 0 ≤ ζ i := by
      unfold ζ roughThreshold
      exact mul_nonneg (mul_nonneg hstrength.le (Real.rpow_nonneg (by linarith only [hLi]) _))
        (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg ((by norm_num : (1:ℝ)≤2).trans hLi))) _)
    have hR' := hP (ℓ i) hℓ' (start i) (ζ i) hsWin ⟨le_rfl,(le_mul_of_one_le_left hζ hK).trans hD.1⟩
    simpa only [one_mul] using hR'
  · have h := physicalArityFullMass_ordinary_eq_covariance_atRadius (P := P) hm (hr₀ i) (hρ i)
      (mul_pos hα (sq_pos_of_pos (hρ i))) hδ (U i) (qₛ i) (L i) (start i) ((mul_comm _ _).trans hrStart) hGapₛ
    have hTime := physicalArityFullMass_congr_radius_time (μₛ i) hα hrₛ (hρ i) hrStart (Xₛ i) 2
    exact Eq.mp (congrArg (fun z : ℂ ↦ ‖(L i:ℂ)*z‖ ≤ C₀) (hTime.trans h)) hM

end FixedMass
