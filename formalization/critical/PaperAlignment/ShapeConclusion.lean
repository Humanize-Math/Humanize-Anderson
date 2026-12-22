import PaperAlignment.ShapeMeasurements
import PaperAlignment.SingleMass
import PaperAlignment.WaveFiniteTest

/-! No mass concentration premise. The reference law is the physical
law from Theorem 1.1 at u = θ - C. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open Single

theorem mass_control (θ m : ℝ) :
    ∀ᶠ j in atTop, MassRate (criticalLaw ψ W θ m) j :=
  (mass_rates (shift := id) (family ψ W)).mono fun _ hj => hj (θ-correction ψ) m

theorem recover_both
    (hc : ∀ θ m, Waves.Accurate (criticalLaw ψ W θ m) θ) :
    KernelRecovers (criticalLaw ψ W) (decoder ψ W) :=
  one_shape hc mass_control

theorem by_measurements (hc : ∀ θ m, Measurements ψ W θ m) :
    KernelRecovers (criticalLaw ψ W) (decoder ψ W) :=
  recover_both (fun θ m => (hc θ m).accurate)

theorem corrected_families
    (hl : ∀ θ, VaryEndpoint.Limit ψ W (θ-correction ψ) (criticalLaw ψ W θ))
    (hp : ∀ φ θ, Comparison φ ψ W (θ-correction φ) (θ-correction ψ))
    (hc : ∀ θ m, Waves.Accurate (criticalLaw ψ W θ m) θ) :
    (∀ φ, criticalLaw φ W = criticalLaw ψ W) ∧
    (∀ φ, KernelRecovers (criticalLaw φ W) (decoder ψ W)) ∧
    ∀ (φ χ : UnitTorusMollifier) (θ m θ' m' : ℝ),
      (criticalLaw φ W θ m = criticalLaw χ W θ' m' ↔ θ = θ' ∧ m = m') ∧
      ((θ,m) ≠ (θ',m') →
        (criticalLaw φ W θ m : Measure Fourier) ⟂ₘ (criticalLaw χ W θ' m' : Measure Fourier)) ∧
      ∀ t : ℝ, 0 < t →
        (orderLaw t (criticalLaw φ W θ m) = orderLaw t (criticalLaw χ W θ' m') ↔
          θ = θ' ∧ m = m') ∧
        ((θ,m) ≠ (θ',m') → (orderLaw t (criticalLaw φ W θ m) : Measure Fourier) ⟂ₘ
          (orderLaw t (criticalLaw χ W θ' m') : Measure Fourier)) :=
  universal hl hp hc mass_control

theorem finite_inputs
    (hl : ∀ θ, VaryEndpoint.Limit ψ W (θ-correction ψ) (criticalLaw ψ W θ))
    (hp : ∀ φ u, Transport φ ψ W u)
    (hc : ∀ θ m, Measurements ψ W θ m) :
    (∀ φ, criticalLaw φ W = criticalLaw ψ W) ∧
    (∀ φ, KernelRecovers (criticalLaw φ W) (decoder ψ W)) ∧
    ∀ (φ χ : UnitTorusMollifier) (θ m θ' m' : ℝ),
      (criticalLaw φ W θ m = criticalLaw χ W θ' m' ↔ θ = θ' ∧ m = m') ∧
      ((θ,m) ≠ (θ',m') →
        (criticalLaw φ W θ m : Measure Fourier) ⟂ₘ (criticalLaw χ W θ' m' : Measure Fourier)) ∧
      ∀ t : ℝ, 0 < t →
        (orderLaw t (criticalLaw φ W θ m) = orderLaw t (criticalLaw χ W θ' m') ↔
          θ = θ' ∧ m = m') ∧
        ((θ,m) ≠ (θ',m') → (orderLaw t (criticalLaw φ W θ m) : Measure Fourier) ⟂ₘ
          (orderLaw t (criticalLaw χ W θ' m') : Measure Fourier)) := by
  apply corrected_families hl _ (fun θ m => (hc θ m).accurate)
  intro φ θ
  simpa only [sub_add_cancel] using (hp φ (θ-correction φ)).comparison

end Critical.Shape
