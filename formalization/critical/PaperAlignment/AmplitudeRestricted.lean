import PaperAlignment.AmplitudeRotation
import PaperAlignment.AmplitudeNoise

/-! Restrict a coupled pair of samples to a common event. No action
on the underlying sample space is needed. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
open Shield.Pulse
open scoped InnerProductSpace
open Tangent.FreeSum TopologicalSpace
open scoped ContinuousMap
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {ε : ℝ} (r : Axes)
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

def restricted (π : Coupling W (rotateNoise r)) (E : Set (ℕ → Ω)) :=
  π.law.restrict (Prod.fst ⁻¹' E)

theorem marginals (π : Coupling W (rotateNoise r)) {E : Set (ℕ → Ω)} (he : MeasurableSet E)
    (hs : ∀ᵐ z ∂π.law, z.2 ∈ E ↔ z.1 ∈ E) :
    MeasurePreserving Prod.fst (restricted r π E) ((μ).restrict E) ∧
    MeasurePreserving Prod.snd (restricted r π E) ((μ).restrict E) := by
  have hh {X : (ℕ → Ω) × (ℕ → Ω) → ℕ → Ω} (hx : MeasurePreserving X π.law (μ)) :
      MeasurePreserving X (π.law.restrict (X ⁻¹' E)) ((μ).restrict E) :=
    ⟨hx.measurable,by rw [← Measure.restrict_map hx.measurable he,hx.map_eq]⟩
  have hq : Prod.fst ⁻¹' E =ᵐ[π.law] Prod.snd ⁻¹' E :=
    hs.mono fun z hz => propext hz.symm
  refine ⟨hh π.left,?_⟩
  rw [restricted,Measure.restrict_congr_set hq]
  exact hh π.right

theorem rotation_of_couplings {F : (ℕ → Ω) → UnitTorusOperator} {E : Set (ℕ → Ω)}
    [SeparableSpace RealTorusL2] [StandardBorelSpace Ω] [Nonempty Ω]
    (he : MeasurableSet E)
    (hs : ∀ (r : Axes) (π : Coupling W (rotateNoise r)), ∀ᵐ z ∂π.law, z.2 ∈ E ↔ z.1 ∈ E)
    (hf : ∀ (r : Axes) (π : Coupling W (rotateNoise r)),
      ∀ᵐ z ∂restricted r π E, ∀ v, r.pull (F z.1 v) = F z.2 (r.pull v)) :
    RotationLaw ((μ).restrict E) F := by
  intro u
  obtain ⟨π⟩ := isometric_coupling W (rotateNoise u)
  have h := marginals u π he (hs u π)
  exact ⟨_,h.1,h.2,hf u π⟩

end Critical.Amplitude
