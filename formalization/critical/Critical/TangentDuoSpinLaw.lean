import Critical.TangentDuoTurnField
import Critical.AnnulusFreeGradientDimensions
import Critical.AnnulusFreeGradientRaw
import Critical.AnnulusFreeGradientBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}


namespace Room

open Board

/-- Ordinary single-sample input for the terminal gradient columns. -/
def TerminalPatterns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ) : Prop :=
  let c := frozenExponent q m.H K
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ 2*κ*m.C ≤ 1 ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t < -β*A → k = s.grid.firstFace t → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        let l := s.grid.firstFace (-β*A)+1
        let r := Real.exp t
        let G := Board.gradientSize A θ
        let a := h.contact hk ht
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(c*A))) ∧
          ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
            (∃ d : ℝ, 1 ≤ d ∧ (k:ℝ) ≤ d ∧
              ThinPrefix s.grid (fun i => h.frozenMask i z) k (d+2) C) ∧
            h.EnergyBound (coord l) k (x.2.1*G) z ∧
            (∀ L : ℝ, h.beamLedger l k z (κ/8) r (x.2.1*G) L) ∧
            ∀ y, ScaledEighth (column a z
              (show 0 < a.S/16 by linarith only [a.positive]) y) y (4*κ) r G

end Room
end Gauge
end Critical.Shield.Method.Vary
