import Critical.TangentDuoSpinLaw
import Critical.TangentSlotTwin
import Critical.AnnulusFreeQuad
import Critical.AnnulusFreeTile

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTwinLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Shot.Backheat Board FreeSum Metric Shot Alarm.OffBall Even.Pieces

variable [StandardBorelSpace Ω]

def TerminalKernel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ) : Prop :=
  let c := frozenExponent q m.H K
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∀ᶠ M in atTop, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        -A ≤ t → t < -β*A → k = s.grid.firstFace t → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R → h.data.i.ε * φ.radius ≤ Real.exp t →
        ∀ {n : ℕ}, 1/(n:ℝ) ≤ Real.exp t → Real.exp t ≤ 2*(1/(n:ℝ)) →
        let l := s.grid.firstFace (-β*A)+1
        let v := h.contact hk.le ht
        let hτ : 0 < v.S/16 := by linarith only [v.positive]
        let L := 256*(1+|M|)*Real.log A/(n:ℝ)
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(c*A))) ∧
        ∀ (u : UnitTorus) (i : FreeSum.Cell n),
          ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile u i) (L/4))).le,
            z.1 ∉ E → z.2 ∉ E → z.1 ∈ h.safe k → z.2 ∈ h.safe k →
            ∀ a : Directions l, ∀ p ∈ FreeSum.patch (1/(n:ℝ)) (M*Real.log A) 0,
            ‖physicalHeatSmoothedKernel hτ (sandwiched v z.1 (h.jointRate (coord l) k z.1 a) -
              sandwiched v z.2 (h.jointRate (coord l) k z.2 a)) (View.baseAt u i p)‖ ≤
              x.2.1*‖a‖/A^11/(1/(n:ℝ))^6

end Room
end Gauge
end Critical.Shield.Method.Vary
