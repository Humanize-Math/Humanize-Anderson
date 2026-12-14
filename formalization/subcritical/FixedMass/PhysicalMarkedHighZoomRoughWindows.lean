import FixedMass.PhysicalMarkedHighZoomClock
import FixedMass.PhysicalOrdinaryHighZoomWindows
import FixedMass.PhysicalOrdinaryMultiscaleWindows
import FixedMass.PhysicalRareRoughWindowPrefixLift

/-! The reached pre-jump window provides the marked selection with
rough exclusions, gaps, and prior activation rates on the full law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarked_highZoom_full_rough_windows
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α c rate A z₁ H rareRate a B Bclamp strength cost : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c)
    (hRate : 0 < rate) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hH : 0 ≤ H)
    (ha : 1 < a) (hClamp : 0 ≤ Bclamp) (hCost : 0 ≤ cost) :
    ∃ Cwin > 0, ∀ {ε : ℕ → ℝ} {S : ℕ → ℕ} {q : ∀ n, Fin (S n) → ScreeningRadius}
      {focus : ∀ n, Fin (S n)} (f : PhysicalMarkedHighZoomClock c a α ε q focus)
      (C₀ zFloor : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hCutoff : Tendsto ε atTop cutoffFilter)
      (hzFloor : Tendsto zFloor atTop (𝓝 0)) (hFloor : ∀ᶠ n in atTop, 0 ≤ zFloor n ∧ zFloor n ≤ z₁),
    let ε' := ε ∘ f.θ
    let L (n : ℕ) := logCutoff (ε' n)
    let r₀ (n : ℕ) := c*ε' n
    let h₀ (n : ℕ) := mul_pos hc (hε (f.θ n))
    let qFull (n : ℕ) := q (f.θ n)
    let d := f.scales
    let r (n : ℕ) := (d.L n)⁻¹
    let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let N (j n : ℕ) := ⌈(ρ j n)⁻¹⌉₊
    let U₀ (n : ℕ) := clampedScreeningInitial hClamp strength (ε' n) (C₀ n)
      (φ.sample W (ε' n)) (φ.measurable_sample W (ε' n))
    let hFull (n : ℕ) := (focus (f.θ n)).isLt.le
    let hCut (j n : ℕ) := Nat.sub_le (focus (f.θ n)).val j
    let U (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (qFull n) ((hCut j n).trans (hFull n))
    let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (qFull n)
    (∀ n, PhysicalOrdinaryReachedWindow P hm (h₀ n) hα (L n) δ a B H
      (ε' n*φ.radius) rate rareRate A (zFloor n) z₁ (f.T n) (U₀ n) (f.qHead n)) →
    (∀ j n, 0 < N j n ∧ 1/(N j n:ℝ) ≤ ρ j n) ∧
    (∀ j n, ∀ᵐ w ∂(μ n), physicalScreeningGapAt m hm (hρ j n) δ ((U j n).operator w)) ∧
    (∀ j n,
      let step := f.stepFull j n
      let u := physicalStagePrefix (qFull n) step ∘ Fin.castSucc
      physicalScreeningProductLaw P (L n) u
        {w | screeningEnergy m hm (qFull n step) (physicalScreeningOnProduct m hm (U₀ n) u) w 0
          < 5*(qFull n step).delta} ≤ ENNReal.ofReal (Real.exp (-(rareRate*L n)))) ∧
    (∀ j K : ℕ, ∀ᶠ n in atTop, μ n
      {w | Cwin*(physicalRoughPolyLog (d.η j) K)^4 <
        ∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (ρ j n) K,
          (physicalScreeningRoughCell hm hα (hρ j n) (U j n) (unitCoarseGridCentre (N j n) i) w)^2} ≤
      ENNReal.ofReal (Real.exp (-((cost+1)*L n)))) := by
  obtain ⟨Cwin,hCwin,hWin⟩ := exists_eventually_physicalScreeningRoughWindow_on_schedule_prefix
    hm hδ hα hRate hA hz₁ hH hCost
  refine ⟨Cwin,hCwin,?_⟩
  intro ε S q focus f C₀ zFloor hε hCutoff hzFloor hFloor ε' L r₀ h₀ qFull d r ρ hρ N U₀ hFull hCut U μ hWindow
  have hL : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp (hCutoff.comp f.strictMono.tendsto_atTop)
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (d.hL₀ n).out
  obtain ⟨hGrid,hGap,hRoughScale,hRoughTail,_,hStepRare⟩ :=
    physicalOrdinaryReachedWindow_rare_schedule_inputs φ W hm hα ha hH ε' r₀ C₀ L zFloor f.T (fun _ ↦ Bclamp)
      (fun n ↦ hε (f.θ n)) h₀ (fun _ ↦ hClamp) hL hFloor f.qHead f.stepHead d f.stop f.cut hCut f.stop_mem
      f.radius_eq f.radius_at_cut f.radius_le hWindow
  refine ⟨hGrid,?_,?_,?_⟩
  · intro j n
    have hG := (measurePreserving_screeningPrefixView P (L n) (hCut j n) (f.qHead n)).quasiMeasurePreserving.ae (hGap j n)
    exact ae_physicalScreeningGapAt_nested_prefix_view hm (hρ j n) (U₀ n) (qFull n) (hFull n) (hCut j n) hG
  · intro j n
    let jump := f.stepFull j n
    let u := physicalStagePrefix (qFull n) jump ∘ Fin.castSucc
    let u' := (f.qHead n ∘ Fin.castLE (f.stepHead j n).isLt) ∘ Fin.castSucc
    have hQ : u' = u := by
      funext k
      exact congrArg (qFull n) (Fin.ext rfl)
    let F (p : Fin jump.val → ScreeningRadius) :=
      physicalScreeningProductLaw P (L n) p
        {w | screeningEnergy m hm (qFull n jump) (physicalScreeningOnProduct m hm (U₀ n) p) w 0
          < 5*(qFull n jump).delta}
    change F u ≤ _
    exact (congrArg F hQ).symm.le.trans (hStepRare j n)
  · intro j K
    have hPre := hWin (fun _ ↦ P) φ (fun _ ↦ W) (N := N j) (Nat.cast_nonneg K) (d.hη₀ j)
      (fun _ ↦ hClamp) (fun n ↦ hε (f.θ n)) hr (hρ j) (d.relativeRadius_lim j) hL hzFloor
      f.qHead (hCut j) (fun _ ↦ 0) (hRoughScale j) (.of_forall (hGap j)) (.of_forall (hRoughTail j))
    filter_upwards [hPre] with n hn
    have hEq := measure_physicalScreeningRoughCell_square_sum_gt_prefix_view (P := P) (L := L n) hm hα (hρ j n)
      (U₀ n) (qFull n) (hFull n) (hCut j n) (unitCoarseGridCentre (N j n))
      (physicalRoughWindowCells (N j n) 0 (r n) (ρ j n) K) (Cwin*(physicalRoughPolyLog (d.η j) K)^4)
    exact hEq.le.trans hn

end FixedMass

