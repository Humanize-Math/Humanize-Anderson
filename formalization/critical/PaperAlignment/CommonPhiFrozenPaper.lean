import PaperAlignment.CommonPhiFrozenMass
import PaperAlignment.CommonPhiFrozenField

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiFrozenPaperFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}


open Method Alarm
open Tangent.Match Lifts
namespace FrozenMatrix
variable {Q : ℝ} {M' : KineticMatrix}

local notation "Args" => (ℝ × State) × MatrixData
variable {c : ℝ} {M D : KineticMatrix}

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {A Cₘ x₀ θ E C J α : ℝ} {N b d : ℕ}

/-- The outer mass bound is unconditional. The point estimate and the
smooth field are obtained on the same interval and for the same scheme,
under the explicit remaining estimates on strictly capped points. -/
theorem frozen_paper (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (hA : 0 < A) (hx : 0 < x₀) (hx' : x₀ ≤ 1/4)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (U : ℕ → ℕ → Finset ℕ) (hU : ∀ i j u, u ∈ U i j → j ≤ u)
    (hne : ∀ i j, (U i j).Nonempty)
    (small : ∀ i, Tendsto (Z i) atTop (𝓝 0)) :
    ∀ᶠ Cₘ : ℝ in atTop, ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ F : C(UnitTorus, ℝ),
      ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      OuterLocalization W φ n Cₘ x₀ F δ ∧
      ∀ a : Gauge W φ m B n, TrialBounds a hβ θ C J A Cₘ x₀ b ha l Z U →
        Directions a hβ θ C E A Cₘ x₀ 70 ∧ Fields a hβ θ C E A Cₘ x₀ 70 := by
  filter_upwards [frozen_mass W φ,eventually_gt_atTop (0:ℝ)] with Cₘ hm hₘ
  filter_upwards [frozen_field W φ m hβ hθ hs hE 70 hA hx hx' hₘ hB d₀ hJ hδ ha l Z U
    hU hne small] with C hC
  filter_upwards [hC] with b hb
  filter_upwards [hb] with B hB'
  intro F hf δ hd
  filter_upwards [hB',hm F hf δ hd] with n hn hn'
  exact ⟨hn' x₀ hx',hn⟩

#print axioms frozen_paper
end FrozenMatrix
end Critical.Shield.Prescribed
