import FixedMass.MeasurableAERestriction
import FixedMass.ScreeningJumpFlow

open Filter MeasureTheory PAM4D
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

/-- Differentiate the inserted mean on the common full-measure set where the physical
screened operators have a positive gap throughout the local interpolation interval. -/
theorem expected_screened_mean_screening_derivative_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m τ c b d v ε : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hc : 0 < c) (hb : 0 ≤ b) (hε : 0 < ε)
    (U M : Ω → UnitTorusOperator) (f : UnitTorusDomain)
    (hMeas : ∀ (t : ℝ) (u : UnitTorusL2), Measurable (fun sample ↦ (U sample - t • M sample) u))
    (hM : ∀ u, Measurable (fun sample ↦ M sample u))
    (hMb : ∀ sample, ‖M sample‖ ≤ d)
    (hUb : ∀ t ∈ Metric.ball v ε, ∀ sample, ‖U sample - t • M sample‖ ≤ b)
    (hSym : ∀ t ∈ Metric.ball v ε, ∀ sample x y,
      ⟪(U sample - t • M sample) x, y⟫_ℂ = ⟪x, (U sample - t • M sample) y⟫_ℂ)
    (hGap : ∀ᵐ sample ∂μ, ∀ t ∈ Metric.ball v ε, ∀ (u : UnitTorusDomain),
      c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m τ hm hτ (U sample - t • M sample) u⟫_ℂ).re) :
    let K := cutoffGreen m τ hm hτ
    let u (sample : Ω) := screenedInverse m τ hm hτ (U sample - v • M sample)
      (regularizedFree m τ hm hτ f)
    HasDerivAt (fun t ↦ τ * ∫ sample,
      (⟪(f : UnitTorusL2), effectivePotential K (U sample - t • M sample) f⟫_ℂ).re ∂μ)
      (-(τ * ∫ sample, (⟪u sample, M sample (u sample)⟫_ℂ).re ∂μ)) v := by
  intro K u
  obtain ⟨E, hE, hTrue, hMP⟩ := exists_measurePreserving_subtype_of_ae hGap
  let ν := μ.comap (Subtype.val : E → Ω)
  have hν : ν Set.univ = μ Set.univ := by
    rw [← hMP.map_eq, Measure.map_apply hMP.measurable MeasurableSet.univ, Set.preimage_univ]
  letI : IsFiniteMeasure ν := ⟨by rw [hν]; exact measure_lt_top μ _⟩
  have hEmb := MeasurableEmbedding.subtype_coe hE
  let A (t : ℝ) (sample : Ω) :=
    (⟪(f : UnitTorusL2), effectivePotential K (U sample - t • M sample) f⟫_ℂ).re
  let D (sample : Ω) := (⟪u sample, M sample (u sample)⟫_ℂ).re
  have hA (t : ℝ) : (∫ sample : E, A t sample ∂ν) = ∫ sample : Ω, A t sample ∂μ :=
    hMP.integral_comp hEmb (A t)
  have hD : (∫ sample : E, D sample ∂ν) = ∫ sample : Ω, D sample ∂μ :=
    hMP.integral_comp hEmb D
  have hDeriv : HasDerivAt (fun t ↦ τ * ∫ sample : E, A t sample ∂ν)
      (-(τ * ∫ sample : E, D sample ∂ν)) v :=
    expected_screened_mean_screening_derivative ν hm hτ hc hb hε
      (U ∘ Subtype.val) (M ∘ Subtype.val) f (fun t y ↦ (hMeas t y).comp hMP.measurable)
      (fun y ↦ (hM y).comp hMP.measurable) (fun sample ↦ hMb sample)
      (fun t ht sample ↦ hUb t ht sample) (fun t ht sample ↦ hSym t ht sample)
      (fun t ht sample ↦ hTrue sample sample.property t ht)
  simpa only [hA, hD] using hDeriv

end FixedMass
