import PaperAlignment.CommonPhiConeUniform
import PaperAlignment.CommonPhiMoveLimit

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiConeLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel)
variable {κ C η : ℝ}


def ZeroSecondAt (k : ℕ) (D J η : ℝ) : Prop :=
  ∀ b < k, ∀ hb : b < a.grid.k,
    let S := restore W ⁻¹' h.safe b
    (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      (channel 0 0 (h.faceSecond hb)).re / (a.grid.t (b+1))^2 ≤ J+η

end PhiPlane

namespace Delayed
variable [Nonempty Ω] {A x₀ Cₘ J : ℝ} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}


/-- One moment of the physical response to the constant source. -/
def ZeroSecondLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ η : ℝ, 0 < η → 
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).ZeroSecondAt (terminalFace a)
            (expense m' (sourceExponent m')) J η


variable [StandardBorelSpace Ω]
theorem ZeroSecondLimit.modes (h : ZeroSecondLimit W φ m A x₀ Cₘ J hB d₀) :
    ModeLimit W φ m A x₀ Cₘ J hB d₀ := by
  intro η hη
  obtain ⟨D,hD,hd⟩ := PhiPlane.uniform_slopes W φ q hη
  refine ⟨D,hD,?_⟩
  filter_upwards [h η hη] with b hb
  filter_upwards [hb] with B hB'
  filter_upwards [hB',hd] with n hn hn'
  intro a i c Gₐ M' hsite p j hj hj' S hs
  have hh := hn a i c Gₐ M' hsite p j hj hj' hs
  obtain ⟨ha,hb'⟩ := hn' (p.interior.phiPlane p.lower p.upper p.matrix) hj'
    (Selection.family hB d₀ b m).moving
  exact ⟨ha,hb',hh⟩

end Delayed
end Critical.Shield.Prescribed
