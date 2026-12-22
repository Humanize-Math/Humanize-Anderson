import PaperAlignment.PowerSigmaComplete
import PaperAlignment.PowerSigmaCumulant

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sigmaSummaryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel




open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus

/-- Uniform physical gradient, exterior tail, and full two-sample
comparison including the feedback of all earlier amplitudes. Both sides
of interior insertions and the terminal incoming face are permitted. -/
theorem T_grad_sigma (σ₀ : ℝ) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (Q K₀ : ℝ) (hK : 0 ≤ K₀) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ →
      ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) (x : State),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∃ h : s.Room (-A,x,0),
      ∀ l : ℕ, (l:ℝ) ≤ Real.exp A →
      ∀ (t : Fin l → ℝ) (y : ∀ i, MarkSite s (t i)),
        (∀ i, t i ≤ -β*A) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-Q*A) ∧
        (∀ z ∉ E, ∀ i, h.FaceGradientRatio (y i) z κ (x.2.1*A^χ)) ∧
        ∀ z ∉ E, ∀ z' ∉ E, ∀ i, h.ComparedAtRatio (y i) z z' δ K₀ χ := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  exact T_grad_ratio W φ Q K₀ hK

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orderedSigmaStatementInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance orderedSigmaStatementSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orderedSigmaStatementBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] Room.dual
local notation "load₀" => b.terminalRows

open Shot.MotionData

variable {ι : Type} [Fintype ι]

/-- Adding the next motion preserves the tangent of the mean and the
sum of all one-slot insertions in every finite joint cumulant. -/
theorem T_onemotion_cumulants_sigma (σ₀ : ℝ) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀)
      {y : ℝ} (p : s.Shot y), s.grid.firstFace y ≤ s.grid.firstFace (-β*A) →
      ∀ (k : ℕ) (X : Column) (ι : Type) [Fintype ι] (J : ι → Atom)
        (T : ι → (ℕ → Ω) → ℂ), (∀ i, Integrable (T i) ν₀) → ∀ c : ℂ,
      let a := h.contact p.bound p.arc
      let U n := (b.terminalMotion n X).response (s.grid.firstFace y)
      let F n i := ratioSlot a (J i) (fun z => T i z - c*markedJumpRatio a z (U n z) (J i))
      (∀ i, Cubic.avg ν₀ (F k i).tangent = Cubic.avg ν₀ (F (k+1) i).tangent) ∧
      Cubic.markedCumulant ν₀ (F k) = Cubic.markedCumulant ν₀ (F (k+1)) := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  exact T_onemotion_ratio_cumulants W φ m B

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

