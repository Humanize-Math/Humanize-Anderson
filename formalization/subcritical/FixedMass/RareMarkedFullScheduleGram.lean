import FixedMass.RareMarkedValidGramLimit
import FixedMass.PhysicalNonlinearPrefix

/-! The selected centered fluctuation is measured on the full schedule.
The scaled projected mean and its zero mode are naturally on the
corresponding valid physical prefix. -/

open Filter Function MeasureTheory PAM4D
open scoped FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedFullScheduleGramUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 3500 in
theorem tendsto_centeredMarkedGram_of_full_physical_schedule
    (d : RareRayleighScales) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α B strength μ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε L C : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (cut : ℕ → ℕ → ℕ) (hcut : ∀ j n, cut j n ≤ N n)
    (ω : ∀ n, Ω × (Fin (N n) → UnitTorusCandidate))
    (hω : ∀ n, validScreeningSample (ω n) = ω n)
    (probe : ℕ → EuclideanRealL2) (hProbe : DenseRange probe) :
    let M (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
    let pref (j n : ℕ) := q n ∘ Fin.castLE (hcut j n)
    let ν (j n : ℕ) := physicalScreeningProductLaw P (L n) (pref j n)
    let U₀ n := clampedScreeningInitial hB strength (ε n) (C n)
      (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
    let Uv j n := physicalScreeningValidOnProduct hm (U₀ n) (pref j n)
    let U j n := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hcut j n)
    let t (j n : ℕ) := α*d.τ j n
    let ht (j n : ℕ) := mul_pos hα (d.hτ₀ j n)
    let K (j n : ℕ) := cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)
    let J j n p := effectiveMarked (K j n) ((Uv j n).operator p)
    let Jraw j n p := effectiveMarked (K j n) ((U j n).operator p)
    let e := torusOperatorMode 1 (0:Grid 4)
    let c (j n : ℕ) := ∫ p,kernelPair (J j n p) e e ∂(ν j n)
    let X (j n i l : ℕ) p := (d.physicalMarkedProbePair hα j n (Jraw j n p) (probe i) (probe l)).re
    (∀ j n p, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((Uv j n).operator p)) →
    (∀ i l, Tendsto (fun p : ℕ × ℕ => centeredKernelStatistic (M p.2)
      (X p.1 p.2 i l) (ω p.2)) rareIteratedLimit (𝓝 0)) →
    Tendsto (fun p : ℕ × ℕ => (c p.1 p.2).re) rareIteratedLimit (𝓝 μ) →
    Tendsto (fun p : ℕ × ℕ => scaledCumulantNorm 0 (Real.sqrt (d.τ p.1 p.2))
      (removeCumulantDiagonal (t p.1 p.2) (physicalRelativeCumulant (ν p.1 p.2) (ht p.1 p.2)
        (fun _ : Fin 1 => J p.1 p.2) physicalMeanEndpointOrder))) rareIteratedLimit (𝓝 0) →
    ∀ f k : EuclideanRealL2,
      Tendsto (fun p => ⟪f,d.centeredMarkedGram hm hα (fun j n => (U j n).operator (ω n)) p k⟫_ℝ)
        rareIteratedLimit (𝓝 (μ*⟪f,k⟫_ℝ)) := by
  intro M pref ν U₀ Uv U t ht K J Jraw e c X hGap hFluct hScalar hProj
  let g (j n : ℕ) := screeningPrefixView (Ω := Ω) (hcut j n)
  let s (j n : ℕ) := g j n (ω n)
  have hg (j n : ℕ) : MeasurePreserving (g j n) (M n) (ν j n) :=
    measurePreserving_screeningPrefixView P (L n) (hcut j n) (q n)
  have hs (j n : ℕ) : validScreeningSample (s j n) = s j n := by
    change g j n (validScreeningSample (ω n)) = g j n (ω n)
    rw [hω]
  let Xv j n i l (p : Ω × (Fin (cut j n) → UnitTorusCandidate)) :=
    (d.physicalMarkedProbePair hα j n (J j n p) (probe i) (probe l)).re
  have hXv (j n i l : ℕ) : Measurable (Xv j n i l) := by
    apply Complex.continuous_re.measurable.comp
    exact measurable_kernelPair (fun v =>
      ((Uv j n).measurable_effectiveAction m (d.τ j n) hm (d.hτ₀ j n) v).snd.fst) _ _
  have hJ (j n : ℕ) (p : Ω × (Fin (N n) → UnitTorusCandidate))
      (hp : validScreeningSample p = p) : J j n (g j n p) = Jraw j n p :=
    validMarked_operator_eq_at_schedule_prefix hm (U₀ n) (q n) (hcut j n) p hp (K j n)
  have hMap (j n i l : ℕ) : X j n i l =ᵐ[M n] Xv j n i l ∘ g j n := by
    filter_upwards [ae_validScreeningSample_eq P (L n) (q n)] with p hp
    simp only [X,Xv,Function.comp_apply,hJ j n p hp]
  have hCent (j n i l : ℕ) : centeredKernelStatistic (ν j n) (Xv j n i l) (s j n) =
      centeredKernelStatistic (M n) (X j n i l) (ω n) := by
    rw [← centeredKernelStatistic_comp_measurePreserving (hg j n) (Xv j n i l) (hXv j n i l) (ω n)]
    simp only [centeredKernelStatistic,← integral_congr_ae (hMap j n i l)]
    simp only [X,Xv,Function.comp_apply,hJ j n (ω n) (hω n)]
  have hFluct' (i l : ℕ) : Tendsto (fun p : ℕ × ℕ =>
      Xv p.1 p.2 i l (s p.1 p.2)-(∫ z,Xv p.1 p.2 i l z ∂(ν p.1 p.2))) rareIteratedLimit (𝓝 0) :=
    (hFluct i l).congr fun p => (hCent p.1 p.2 i l).symm
  have h := d.tendsto_centeredMarkedGram_of_validPhysical_marked_probes hm hδ hα hB φ WN ε L C hε
    cut pref s hs probe hProbe hGap hFluct' hScalar hProj
  have hOp : (fun j n => (physicalScreeningOnProduct m hm (U₀ n) (pref j n)).operator (s j n)) =
      fun j n => (U j n).operator (ω n) := funext fun j => funext fun n =>
        (physicalScreeningOnSchedulePrefix_operator m hm (U₀ n) (q n) (hcut j n) (ω n)).symm
  simpa only [hOp] using h

end RareRayleighScales
end FixedMass
