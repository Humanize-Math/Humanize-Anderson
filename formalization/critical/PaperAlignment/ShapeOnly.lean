import PaperAlignment.ShapeMembership
import PaperAlignment.VaryOriginLimit

/-! No matrix comparison assumption is needed to compare shapes.
Only a finite approximation of one inverse law by the other is used. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u m : ℝ} {x : ℕ → Frame} {c : ℕ → ℝ}


open Single

theorem finite_only (hp : ∀ φ θ, BoundedComparison φ ψ W (θ-correction φ)) :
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
  have he (φ : UnitTorusMollifier) : criticalLaw φ W = criticalLaw ψ W :=
    funext fun θ => one_comparison (hp φ θ)
  refine ⟨he,fun φ => by rw [he φ]; exact recover_fixed ψ W,?_⟩
  intro φ χ θ m θ' m'
  rw [he φ,he χ]
  exact fixed_joint θ m θ' m'

theorem limit_of_marks (h : Marks φ W u) : Limit φ W u (laws φ W u) :=
  h.limit (inclusion φ W u)

theorem all_clusters {x : ℕ → Frame} {c : ℕ → ℝ}
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hne : ¬Tendsto (fun n => score ((x n).law φ W (c n))) atTop (𝓝 0)) :
    ∃ (ρ : ℕ → ℕ) (s : ℝ), StrictMono ρ ∧
      Tendsto (fun n => (x (ρ n)).law φ W (c (ρ n))) atTop (𝓝 (laws φ W u s)) :=
  canonical_subsequence (x := x) (c := c) (inclusion φ W u) hw hne

end Critical.Shape
