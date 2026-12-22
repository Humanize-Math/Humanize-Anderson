import PaperAlignment.VaryEndpointPhysical
import Critical.CountableNoise

/-! No restrictions on the probability space carrying the noise.
The same physical terminal intervals and the same detector lower
bound work simultaneously for all realizations. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Filter Topology Trajectory.Chart Shooting
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {x : ℕ → Frame} {u : ℝ}


namespace Frame
variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : ProbabilityMeasure Ξ}
  (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ))

theorem law_eq_of_whiteNoiseLaw (p : Frame) : p.law φ W = p.law φ V := by
  funext c
  apply ProbabilityMeasure.toMeasure_injective
  let F := fun x => kernel16 ((p.point c).directInverse x)
  have he := φ.law_sample_eq_of_whiteNoiseLaw W V p.i.positive
  have hm : Measurable F := kernel16_continuous.measurable.comp (p.point c).directInverse_measurable
  have h := congrArg (Measure.map F) he
  rw [Measure.map_map hm (φ.measurable_sample _ _), Measure.map_map hm (φ.measurable_sample _ _)] at h
  rw [← p.law_eq φ W c,← p.law_eq φ V c]
  exact h

theorem referenceMass_eq_of_whiteNoiseLaw (p : Frame) :
    p.referenceMass φ W = p.referenceMass φ V := by
  rw [referenceMass, referenceMass, law_eq_of_whiteNoiseLaw φ W V p]

end Frame

theorem physical_bands_any_noise
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    (∃ (I : ℕ → Interval) (δ : ℝ), 0 < δ ∧ (∀ n, (I n).1 < (I n).2) ∧
      IsCompact (closure (⋃ n, (x n).law φ W '' points (I n))) ∧
      (∀ {σ : ℕ → ℕ} {c : ℕ → ℝ} {ν : Law},
        Tendsto σ atTop atTop → (∀ᶠ n in atTop, c n ∈ points (I (σ n))) →
        Tendsto (fun n => (x (σ n)).law φ W (c n)) atTop (𝓝 ν) → NonGaussian testLaw ν) ∧
      ∀ᶠ n in atTop, |(x n).referenceMass φ W - 1| ≤ (x n).outerRadius φ ∧
        ∀ z ∈ points (I n), |z-1| < (x n).outerRadius φ ∧ δ ≤ score ((x n).law φ W z)) ∧
    ∀ c : ℕ → ℝ, (∀ᶠ n in atTop, (x n).outerRadius φ ≤ |c n - 1|) →
      Tendsto (fun n => score ((x n).law φ W (c n))) atTop (𝓝 0) ∧
        ∀ t : ℝ, 0 < t → Tendsto (fun n => (P : Measure Ω).real
          {ω | t ≤ ‖to94 (kernel16 ((x n).value φ W (c n) ω))‖}) atTop (𝓝 0) := by
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  refine ⟨?_,fun c hc => ⟨Frame.exterior_escape φ W hw.length hc,
    fun t ht => Frame.exterior_probability φ W hw.length hc ht⟩⟩
  simp_rw [Frame.law_eq_of_whiteNoiseLaw φ W V,
    Frame.referenceMass_eq_of_whiteNoiseLaw φ W V]
  exact (physical_bands φ V hw).1

end Critical.VaryEndpoint
