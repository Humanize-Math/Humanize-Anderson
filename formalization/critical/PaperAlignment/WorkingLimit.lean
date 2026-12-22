import PaperAlignment.WorkingJoint
import PaperAlignment.KineticDomain

/-! Working parameters in the fixed kinetic cube of the manuscript. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Trajectory.FirstContact Trajectory.Body Method.Vary
open scoped FixedMass NNReal InnerProductSpace Matrix
set_option maxHeartbeats 890000
set_option maxRecDepth 3200

namespace Working
variable {β L J c g q x₀ r : ℝ} {M D : KineticMatrix}

open Alarm Method
open scoped FixedMass
local instance workingLimitSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {B : ℝ} {a : Plan β} {m : Method a.setup}
  {x : Trajectory.Body}



open Modes.Anisotropic
variable {scope scope' : Course (Space Ω) m → Prop}
    {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {v' : ℕ → Visit (law P : Measure (Space Ω)) scope'}
    {n : ℕ → ℕ} {l y t : ℕ → ℝ} {A R : ℕ → KineticMatrix}

theorem extract_models (hn : Tendsto n atTop atTop)
    (hp : ∀ i, Pair (n i) (A i) (R i))
    (ha : ∀ i, Model W φ B (l i) (y i) (t i) (A i) (v i).p)
    (hr : ∀ i, Model W φ B (l i) (y i) (t i) (R i) (v' i).p) :
    ∃ (ρ : ℕ → ℕ) (F : KineticMatrix), StrictMono ρ ∧ F.det ≠ 0 ∧
      FixedLimit F (v ∘ ρ) ∧ FixedLimit F (v' ∘ ρ) ∧
      Tendsto (A ∘ ρ) atTop (𝓝 (Fᵀ*F)) ∧ Tendsto (R ∘ ρ) atTop (𝓝 (Fᵀ*F)) := by
  obtain ⟨ρ,F,hρ,hF,hg,h₁,h₂⟩ := extract_pair hn hp
  refine ⟨ρ,F,hρ,hF,⟨hg,A ∘ ρ,fun i => small_cube (hp (ρ i)).physical,
    fun i => (hp (ρ i)).physical,h₁,?_⟩,⟨hg,R ∘ ρ,fun i => small_cube (hp (ρ i)).reference,
    fun i => (hp (ρ i)).reference,h₂,?_⟩,h₁,h₂⟩
  · intro j
    obtain ⟨_,_,_,_,_,_,_,hh⟩ := ha (ρ j)
    exact hh
  · intro j
    obtain ⟨_,_,_,_,_,_,_,hh⟩ := hr (ρ j)
    exact hh

end Working
end Critical.Shield.Prescribed
