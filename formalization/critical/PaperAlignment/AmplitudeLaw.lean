import PaperAlignment.AmplitudeRotation
import PaperAlignment.AmplitudeBoard

/-! Spectral symmetry is a consequence of the actual safe-set
response law when the physical principal matrix is dI. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Critical.Amplitude (axisRead scalarLine threeRows LastAxis)

open TwoLoop.Return.Difference

namespace Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "V₀" => Tangent.Match.Velocity MatrixData
variable (p : s.Shot y) (hw : ∀ᶠ u in 𝓝 w, s.Room u) {σ : ℝ} {X : V₀}
local notation "h₀" => hw.self_of_nhds

theorem symmetry_of_response (hg : G w.2.1 = Amplitude.principal d)
    (hl : Amplitude.RotationLaw ((ν₀).restrict ((h₀).safe (s.grid.firstFace y))) (fun z => p.forwardMap (h₀) σ z X)) :
    Amplitude.AxisSymmetry (p.pairedSymbol (h₀) hw σ X) := by
  rw [pairedSymbol_apply]
  apply Amplitude.paired_symmetry
  intro r k
  have hd : (h₀).data.G = Amplitude.principal d := ((values _ _ (h₀).inside).2.2).trans hg
  have he : p.factorAt (h₀) (r.act k) = p.factorAt (h₀) k := by
    unfold factorAt
    rw [hd,Amplitude.scalar_symbol]
  change p.factorAt (h₀) (r.act k) * (∫ z, TwoLoop.Physical.obs (r.act k)
    (p.forwardMap (h₀) σ z X) ∂((ν₀).restrict ((h₀).safe (s.grid.firstFace y)))) =
    p.factorAt (h₀) k * (∫ z, TwoLoop.Physical.obs k
    (p.forwardMap (h₀) σ z X) ∂((ν₀).restrict ((h₀).safe (s.grid.firstFace y))))
  rw [he,Amplitude.average_symmetry r k (p.finite_forward (h₀) hw σ X) hl]

end Gauge.Shot
namespace Gauge.Board

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b₀ : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "P₀" => s.scheduled b₀.fit b₀.small (min_le_right endIndex endIndex)
local notation "H₀" => b₀.room.self_of_nhds
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "V₀" => Tangent.Match.Velocity MatrixData

def Rotating (X : V₀) : Prop :=
  Amplitude.RotationLaw
    ((ν₀).restrict ((H₀).safe (s.grid.firstFace (Real.log
      (Tangent.Radii.radius N A θ (min endIndex endIndex))))))
    (fun z => (P₀).forwardMap (H₀) (Tangent.Radii.radius N A θ 0) z X)

theorem rotations (hg : G w.2.1 = Amplitude.principal d)
    (hl : b₀.Rotating (1,0,0,0)) (hm : b₀.Rotating (0,1,0,0))
    (hv : b₀.Rotating (0,0,1,0)) (hu : b₀.Rotating (0,0,0,scalarLine)) :
    Amplitude.FourChecks (b₀.meanField endIndex) :=
  ⟨(P₀).symmetry_of_response b₀.room hg hl,(P₀).symmetry_of_response b₀.room hg hm,
   (P₀).symmetry_of_response b₀.room hg hv,(P₀).symmetry_of_response b₀.room hg hu⟩

#print axioms rotations
end Gauge.Board
end Critical.Shield.Method.Vary
