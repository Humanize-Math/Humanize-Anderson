import Critical.SpatialRestartOrbitTerminalDriver
import Critical.AnnulusFreeRowReal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinRealInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance duoSpinRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


theorem spin_real (i : ℕ) (X : Column) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe ((level) (i+1))),
      ∀ V : D₁, PreservesReal (b.spinRead i X z + b.turnTest i z V) := by
  let p := s.flat_shot b.grid i
  let a := b.front i
  let l := (level) i
  let v := forward (r₀) w.2.1.2.1 X
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hi : l ≤ s.grid.k := p.bound
  have hroot :
      ∀ᵐ z ∂(ν₀).restrict (h.safe l), PreservesReal (b.spinRoot i X z) := by
    filter_upwards [ae_restrict_of_ae (h.joint_real (π₁) hi),
      ae_restrict_mem (h.safe_meas hi),h.tangentJet_eq b.room hi v] with z hz hs ht
    have hjoint := hz (h.safe_good hs)
    have hG : PreservesReal (a.G z) := h.real_inverse p.bound p.arc z
    have hU : PreservesReal (c • (b.terminalMotion i X).response l z) := by
      intro f
      let x := (b.terminalMotion i X).perturb.average volume z
      change unitTorusL2Conjugation ((c • (h.jointRate (π₁) l z x)) f) =
        (c • (h.jointRate (π₁) l z x)) (unitTorusL2Conjugation f)
      rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,hjoint x]
    have hD : PreservesReal (b.earlierJet i X v c l z) := by
      change PreservesReal (h.tangentJet l z v - c • (b.terminalMotion i X).response l z)
      rw [ht]
      intro f
      simp only [ContinuousLinearMap.sub_apply,map_sub,hU _,h.jet_real v s.surface l z f]
    have hcur : PreservesReal (b.earlierMark i X v c p z) :=
      Shot.sandwich_real _ _ _ hG hD
    intro f
    change unitTorusL2Conjugation
      ((b.earlierMark i X v c p z - Reading.projected (p.expected h (r₀) X)) f) =
      (b.earlierMark i X v c p z - Reading.projected (p.expected h (r₀) X))
        (unitTorusL2Conjugation f)
    simp only [ContinuousLinearMap.sub_apply,map_sub,hcur _,diagonal_real _ _]
  filter_upwards [ae_mono (Measure.restrict_mono
    (h.heat_safe (b.terminal_levels (Nat.le_succ i))) le_rfl) hroot,
    b.spinRead_eq i X, b.turnTest_real (i:=i)] with z hz he ht
  intro V
  rw [← he]
  exact hz.add (ht V)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
