import FixedMass.RareMarkedFullScheduleGram
import FixedMass.RareRayleighCompactChoice

/-! The selected full sample uses the deterministic marked response and
mean-profile limits from its original reached physical clock. -/

open Filter Function MeasureTheory PAM4D
open scoped FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedSelectedFullGramUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem tendsto_centeredMarkedGram_on_full_schedule_subsequence
    (d : RareRayleighScales) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α B strength μ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε L C : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (cut : ℕ → ℕ → ℕ) (hcut : ∀ j n, cut j n ≤ N n)
    (probe : ℕ → EuclideanRealL2) (hProbe : DenseRange probe)
    (θ : ℕ → ℕ) (hθ : StrictMono θ) (p : ∀ n, Ω × (Fin (N (θ n)) → UnitTorusCandidate))
    (hp : ∀ n, validScreeningSample (p n) = p n) :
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
    (∀ i l, Tendsto (fun v : ℕ × ℕ => centeredKernelStatistic (M (θ v.2))
      (X v.1 (θ v.2) i l) (p v.2)) rareIteratedLimit (𝓝 0)) →
    Tendsto (fun v : ℕ × ℕ => (c v.1 v.2).re) rareIteratedLimit (𝓝 μ) →
    Tendsto (fun v : ℕ × ℕ => scaledCumulantNorm 0 (Real.sqrt (d.τ v.1 v.2))
      (removeCumulantDiagonal (t v.1 v.2) (physicalRelativeCumulant (ν v.1 v.2) (ht v.1 v.2)
        (fun _ : Fin 1 => J v.1 v.2) physicalMeanEndpointOrder))) rareIteratedLimit (𝓝 0) →
    ∀ f k : EuclideanRealL2,
      Tendsto (fun v => ⟪f,(d.subsequence θ hθ).centeredMarkedGram hm hα
        (fun j n => (U j (θ n)).operator (p n)) v k⟫_ℝ)
        rareIteratedLimit (𝓝 (μ*⟪f,k⟫_ℝ)) := by
  intro M pref ν U₀ Uv U t ht K J Jraw e c X hGap hFluct hScalar hProj
  let d' := d.subsequence θ hθ
  have h := d'.tendsto_centeredMarkedGram_of_full_physical_schedule
    (P := P) (μ := μ) (strength := strength) hm hδ hα hB φ WN
    (fun n => ε (θ n)) (fun n => L (θ n)) (fun n => C (θ n)) (fun n => hε (θ n))
    (fun n => q (θ n)) (fun j n => cut j (θ n)) (fun j n => hcut j (θ n)) p hp probe hProbe
  have hScalar' := hScalar.comp (tendsto_rareIterated_subsequence θ hθ)
  have hProj' := hProj.comp (tendsto_rareIterated_subsequence θ hθ)
  refine h ?_ ?_ ?_ ?_
  · exact fun j n => hGap j (θ n)
  · exact hFluct
  · exact hScalar'
  · exact hProj'

end RareRayleighScales
end FixedMass
