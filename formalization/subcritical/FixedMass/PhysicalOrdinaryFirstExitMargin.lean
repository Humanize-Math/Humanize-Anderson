import FixedMass.PhysicalOrdinaryFirstExit

/-! The cutoff sequence tests an observed threshold while preserving the
threshold and rate of the continuation history. -/

open Filter MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem physicalOrdinary_margin_exponent (rate L z : ℝ) :
    ((8/7:ℝ)^2*rate)*L*(7*z/8)^2 = rate*L*z^2 := by ring

theorem eventually_physicalOrdinary_margin_threshold_ge
    {I : Type*} {l : Filter I} {ζ z : I → ℝ} {w : ℝ} (hw : 0 < w)
    (hζ : Tendsto ζ l (𝓝 0)) (hz : Tendsto z l (𝓝 w)) :
    ∀ᶠ n in l, ζ n ≤ 7*z n/8 := by
  have hw' : 0 < (7:ℝ)/8*w := by positivity
  have hlim : Tendsto (fun n ↦ 7 * z n / 8) l (𝓝 (7*w/8)) :=
    (hz.const_mul 7).div_const 8
  exact (hζ.eventually_lt hlim (by linarith only [hw])).mono (fun _ h ↦ h.le)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem eventually_physicalOrdinary_observedTail_of_three_sequence_cases
    {I : ℝ → Type*} (d : ∀ ε, I ε → ContinuationData) (N : ∀ ε, I ε → ℕ)
    (r : ∀ ε, I ε → ℕ → ℝ → ℝ) (observed : ℝ → ℝ) {c z₁ rate : ℝ} (hc : 0 < c)
    (hActual : ∀ᶠ ε in cutoffFilter, ∀ p : I ε,
      0<ε ∧ ε<1 ∧ (d ε p).logScale = logCutoff ε ∧ (d ε p).tailConstant = rate ∧
      0 < (d ε p).zMin ∧ (d ε p).zMax ≤ z₁ ∧
      ∀ i ≤ N ε p, ∀ u ∈ Icc (0:ℝ) 1, c*ε ≤ r ε p i u) :
    let J (ε : ℝ) := Σ p : I ε, OrdinaryContinuationObservation (d ε p) (N ε p)
    let radius (ε : ℝ) (j : J ε) := r ε j.1 j.2.stage j.2.time
    let z (ε : ℝ) (j : J ε) := j.2.threshold
    let tail (ε : ℝ) (j : J ε) := (d ε j.1).tailBefore j.2.stage j.2.time (observed j.2.threshold)
    let Fail (ε : ℕ → ℝ) (j : ∀ n, J (ε n)) :=
      Tendsto ε atTop cutoffFilter ∧
      (∀ n, 0 < ε n ∧ ε n < 1 ∧ c*ε n ≤ radius (ε n) (j n) ∧ 0 < z (ε n) (j n) ∧ z (ε n) (j n) ≤ z₁) ∧
      (∀ n, Real.exp (-(rate*logCutoff (ε n)*(z (ε n) (j n))^2)) ≤ tail (ε n) (j n))
    (∀ ε j, Fail ε j → Tendsto (fun n ↦ z (ε n) (j n)) atTop (𝓝[>] (0:ℝ)) → False) →
    (∀ ε j {s w t : ℝ}, Fail ε j → 0 < s → w ∈ Ioc 0 z₁ → t ∈ Icc 0 1 →
      Tendsto (fun n ↦ ε n/radius (ε n) (j n)) atTop (𝓝 s) →
      Tendsto (fun n ↦ z (ε n) (j n)) atTop (𝓝 w) →
      Tendsto (fun n ↦ scaleFraction (ε n) c (radius (ε n) (j n))) atTop (𝓝 t) → False) →
    (∀ ε j {w t : ℝ}, Fail ε j → w ∈ Ioc 0 z₁ → t ∈ Icc 0 1 →
      Tendsto (fun n ↦ ε n/radius (ε n) (j n)) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun n ↦ z (ε n) (j n)) atTop (𝓝 w) →
      Tendsto (fun n ↦ scaleFraction (ε n) c (radius (ε n) (j n))) atTop (𝓝 t) → False) →
    ∀ᶠ ε in cutoffFilter, ∀ p : I ε, ∀ i ≤ N ε p, (d ε p).History i → ∀ u ∈ Icc (0:ℝ) 1,
      (d ε p).MeanPrefix i u → (d ε p).weakBefore i u → (d ε p).momentsBefore i u →
      ∀ z ∈ Icc (d ε p).zMin (d ε p).zMax,
        (d ε p).tailBefore i u (observed z) < (d ε p).roughBound z := by
  intro J radius z tail Fail hSmall hBounded hHigh
  have hScale : ∀ᶠ ε in cutoffFilter, ∀ j : J ε,
      0<ε ∧ ε<1 ∧ c*ε ≤ radius ε j ∧ 0<z ε j ∧ z ε j ≤ z₁ := by
    filter_upwards [hActual] with ε hε j
    obtain ⟨hε₀,hε₁,_,_,hzMin,hzMax,hr⟩ := hε j.1
    exact ⟨hε₀,hε₁,hr _ j.2.stage_le _ j.2.time_mem,hzMin.trans_le j.2.threshold_mem.1,
      j.2.threshold_mem.2.trans hzMax⟩
  have hAll := eventually_physicalOrdinary_strict_of_three_sequence_cases radius z tail hc hScale hSmall hBounded hHigh
  filter_upwards [hAll,hActual] with ε hε hw p i hi hHistory u hu hMean hWeak hMom
  intro z hz
  let j : J ε := ⟨p,⟨i,u,z,hi,hu,hz,hHistory,hMean,hWeak,hMom⟩⟩
  have h := hε j
  change (d ε p).tailBefore i u (observed z) < Real.exp (-(rate*logCutoff ε*z^2)) at h
  have hLog := (hw p).2.2.1
  have hRate := (hw p).2.2.2.1
  simpa only [ContinuationData.roughBound,hLog,hRate,neg_mul] using h


set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem eventually_physicalOrdinary_observedTail_with_rate_of_three_sequence_cases
    {I : ℝ → Type*} (d : ∀ ε, I ε → ContinuationData) (N : ∀ ε, I ε → ℕ)
    (r : ∀ ε, I ε → ℕ → ℝ → ℝ) (observed : ℝ → ℝ) {c z₁ rate : ℝ} (hc : 0 < c)
    (hActual : ∀ᶠ ε in cutoffFilter, ∀ p : I ε,
      0<ε ∧ ε<1 ∧ 0 < (d ε p).zMin ∧ (d ε p).zMax ≤ z₁ ∧
      ∀ i ≤ N ε p, ∀ u ∈ Icc (0:ℝ) 1, c*ε ≤ r ε p i u) :
    let J (ε : ℝ) := Σ p : I ε, OrdinaryContinuationObservation (d ε p) (N ε p)
    let radius (ε : ℝ) (j : J ε) := r ε j.1 j.2.stage j.2.time
    let z (ε : ℝ) (j : J ε) := j.2.threshold
    let tail (ε : ℝ) (j : J ε) := (d ε j.1).tailBefore j.2.stage j.2.time (observed j.2.threshold)
    let Fail (ε : ℕ → ℝ) (j : ∀ n, J (ε n)) :=
      Tendsto ε atTop cutoffFilter ∧
      (∀ n, 0 < ε n ∧ ε n < 1 ∧ c*ε n ≤ radius (ε n) (j n) ∧ 0 < z (ε n) (j n) ∧ z (ε n) (j n) ≤ z₁) ∧
      (∀ n, Real.exp (-(rate*logCutoff (ε n)*(z (ε n) (j n))^2)) ≤ tail (ε n) (j n))
    (∀ ε j, Fail ε j → Tendsto (fun n ↦ z (ε n) (j n)) atTop (𝓝[>] (0:ℝ)) → False) →
    (∀ ε j {s w t : ℝ}, Fail ε j → 0 < s → w ∈ Ioc 0 z₁ → t ∈ Icc 0 1 →
      Tendsto (fun n ↦ ε n/radius (ε n) (j n)) atTop (𝓝 s) →
      Tendsto (fun n ↦ z (ε n) (j n)) atTop (𝓝 w) →
      Tendsto (fun n ↦ scaleFraction (ε n) c (radius (ε n) (j n))) atTop (𝓝 t) → False) →
    (∀ ε j {w t : ℝ}, Fail ε j → w ∈ Ioc 0 z₁ → t ∈ Icc 0 1 →
      Tendsto (fun n ↦ ε n/radius (ε n) (j n)) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun n ↦ z (ε n) (j n)) atTop (𝓝 w) →
      Tendsto (fun n ↦ scaleFraction (ε n) c (radius (ε n) (j n))) atTop (𝓝 t) → False) →
    ∀ᶠ ε in cutoffFilter, ∀ p : I ε, ∀ i ≤ N ε p, (d ε p).History i → ∀ u ∈ Icc (0:ℝ) 1,
      (d ε p).MeanPrefix i u → (d ε p).weakBefore i u → (d ε p).momentsBefore i u →
      ∀ z ∈ Icc (d ε p).zMin (d ε p).zMax,
        (d ε p).tailBefore i u (observed z) < Real.exp (-(rate*logCutoff ε*z^2)) := by
  intro J radius z tail Fail hSmall hBounded hHigh
  have hScale : ∀ᶠ ε in cutoffFilter, ∀ j : J ε,
      0<ε ∧ ε<1 ∧ c*ε ≤ radius ε j ∧ 0<z ε j ∧ z ε j ≤ z₁ := by
    filter_upwards [hActual] with ε hε j
    obtain ⟨hε₀,hε₁,hzMin,hzMax,hr⟩ := hε j.1
    exact ⟨hε₀,hε₁,hr _ j.2.stage_le _ j.2.time_mem,hzMin.trans_le j.2.threshold_mem.1,
      j.2.threshold_mem.2.trans hzMax⟩
  have hAll := eventually_physicalOrdinary_strict_of_three_sequence_cases radius z tail hc hScale hSmall hBounded hHigh
  filter_upwards [hAll] with ε hε p i hi hHistory u hu hMean hWeak hMom
  intro z hz
  let j : J ε := ⟨p,⟨i,u,z,hi,hu,hz,hHistory,hMean,hWeak,hMom⟩⟩
  exact hε j

end FixedMass

