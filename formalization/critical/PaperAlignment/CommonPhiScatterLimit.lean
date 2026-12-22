import PaperAlignment.CommonPhiScatterIdentity
import PaperAlignment.CommonPhiWalkLimit

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiScatterLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Micro
local notation "c₀" => cutoffGreenSymbol (a.grid.t (j+1)) 1

local notation "f₀" => Mass.unitVector
variable {k' : Grid 4}

def VarianceAt (k : ℕ) (D J η R : ℝ) (i : Cutoff) : Prop :=
  ∀ b < k, ∀ hb : b < a.grid.k, R*i.ε^2 < a.grid.t (b+1) →
    let S := restore W ⁻¹' h.safe b
    (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      (∑ e ∈ bandSet (α₀) (a.grid.t (b+1)) n i.positive,
        cutoffGreenSymbol (a.grid.t (b+1)) ((α₀).ω e)^2 *
          h.responseVariance hb e) ≤ J-1+η

end PhiPlane

namespace Delayed
variable [Nonempty Ω] {A x₀ Cₘ J : ℝ} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}

/-- The remaining second moment is an explicit finite average of variances
of off-diagonal entries in the actual measured Fourier table. -/
def VarianceLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ c₀ : ℝ, 0 < c₀ →
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).VarianceAt (terminalFace a)
            (expense m' (sourceExponent m')) J η (Real.exp (c₀*Real.sqrt n)) i

variable [StandardBorelSpace Ω]
omit [Nonempty Ω] in
theorem VarianceLimit.walk (hA : 0 ≤ A)
    (h : VarianceLimit W φ m A x₀ Cₘ J hB d₀) :
    WalkSecondLimit W φ m A x₀ Cₘ J hB d₀ := by
  intro η hη c₀ hc₀
  filter_upwards [h η hη c₀ hc₀] with b hb
  filter_upwards [hb] with B hB'
  filter_upwards [hB',tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Real.exp 4))] with n hn hn'
  intro a i c Gₐ M' hsite p j hj hj' hu S hs
  have he := hn a i c Gₐ M' hsite p j hj hj' hu hs
  have hi := (p.physical_band hsite hj hj' hA).1
  let d := p.interior.phiPlane p.lower p.upper p.matrix
  rw [d.variance_sum hj' (Selection.family hB d₀ b m).moving i.positive hn' hi]
  exact he

end Delayed
end Critical.Shield.Prescribed
