import FixedMass.MicroscopicNoiseLawUniqueness
import FixedMass.RegionalNoiseProbeReconstruction

/-! The continuous mollified sample and an additional physical probe
have the same joint law for every witness of white noise. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalCoupledSampleProbeLaw_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {Q : Measure Ξ}

theorem UnitTorusMollifier.law_sample_and_probe_eq_of_whiteNoiseLaw [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) (ℓ : RealTorusL2) :
    P.map (fun p ↦ (φ.sample W ε p,W.evaluate ℓ p)) =
      Q.map (fun p ↦ (φ.sample V ε p,V.evaluate ℓ p)) := by
  let d := TopologicalSpace.denseSeq UnitTorus
  let tests : Option ℕ → RealTorusL2 := fun i ↦ i.elim ℓ (fun n ↦ φ.test hε (d n))
  let R (x : Option ℕ → ℂ) := (microscopicSampleFromProbes (fun i ↦ x (some i)),(x none).re)
  let F (ω : Ω) (i : Option ℕ) := (W.evaluate (tests i) ω : ℂ)
  let G (ω : Ξ) (i : Option ℕ) := (V.evaluate (tests i) ω : ℂ)
  have hF : Measurable F := measurable_pi_lambda _ fun i ↦
    Complex.continuous_ofReal.measurable.comp (W.measurable_evaluate (tests i))
  have hG : Measurable G := measurable_pi_lambda _ fun i ↦
    Complex.continuous_ofReal.measurable.comp (V.measurable_evaluate (tests i))
  have hR : Measurable R :=
    (measurable_microscopicSampleFromProbes.comp (measurable_pi_lambda _ fun i ↦ measurable_pi_apply (some i))).prodMk
      (Complex.continuous_re.measurable.comp (measurable_pi_apply none))
  have hLaw : P.map F = Q.map G := whiteNoise_countable_complex_test_law_eq W V tests
  have hW : (fun p ↦ (φ.sample W ε p,W.evaluate ℓ p)) =ᵐ[P] R ∘ F := by
    filter_upwards [ae_all_iff.mpr (fun n : ℕ ↦ φ.sample_ae W hε (d n))] with p hp
    apply Prod.ext
    · change φ.sample W ε p = microscopicSampleFromProbes (fun i ↦ (W.evaluate (φ.test hε (d i)) p : ℂ))
      have hp' (i : ℕ) : φ.sample W ε p (d i) = (W.evaluate (φ.test hε (d i)) p : ℂ) := hp i
      rw [← funext hp']
      exact (microscopicSampleFromProbes_dense (φ.sample W ε p)).symm
    · rfl
  have hV : (fun p ↦ (φ.sample V ε p,V.evaluate ℓ p)) =ᵐ[Q] R ∘ G := by
    filter_upwards [ae_all_iff.mpr (fun n : ℕ ↦ φ.sample_ae V hε (d n))] with p hp
    apply Prod.ext
    · change φ.sample V ε p = microscopicSampleFromProbes (fun i ↦ (V.evaluate (φ.test hε (d i)) p : ℂ))
      have hp' (i : ℕ) : φ.sample V ε p (d i) = (V.evaluate (φ.test hε (d i)) p : ℂ) := hp i
      rw [← funext hp']
      exact (microscopicSampleFromProbes_dense (φ.sample V ε p)).symm
    · rfl
  rw [Measure.map_congr hW,Measure.map_congr hV,← Measure.map_map hR hF,← Measure.map_map hR hG,hLaw]

end FixedMass
