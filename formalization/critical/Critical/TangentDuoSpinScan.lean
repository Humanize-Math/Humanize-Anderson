import Critical.TangentDuoSpinMoved
import Critical.AnnulusFreeProbeMove

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinScanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000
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
local instance duoSpinScanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinScanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even


variable {x : UnitTorus} (π : Coupling W (shiftNoise x))
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem probe_move (i : ℕ) (r ℓ : ℝ)
    {T U : Op} (ht : ∀ f, U (torusTranslationIsometry x f) = torusTranslationIsometry x (T f))
    (y : UnitTorus) :
    (s.flat_shot b.grid i).cubeIntegral h r ℓ U (y+x) =
    (s.flat_shot b.grid i).cubeIntegral h r ℓ T y := by
  let p := s.flat_shot b.grid i
  let F (V : Op) := fun u => (p.cubeEntry h V u).re
  change (r^8)⁻¹ * tiles r ℓ (F U) (y+x) = (r^8)⁻¹ * tiles r ℓ (F T) y
  rw [moved_cell,moved_cell]
  apply congrArg ((r^8)⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards with u
  have he (v : UnitTorus) : v + (y+x) = x + (v+y) := by abel
  simp only [F,Shot.cubeEntry,physicalHeatSmoothedKernel,Prod.fst_add,Prod.snd_add,he,
    ← physicalHeatVector_translate,ht,LinearIsometryEquiv.inner_map_map]

def ShiftSafe : Prop := ∀ᵐ z ∂π.law, z.1 ∈ b.good ↔ z.2 ∈ b.good

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shift_safe (hm : MovingProbes m) (k : ℕ)
    (he : b.good = h.safe k) : b.ShiftSafe π := by
  filter_upwards [h.moved_data π] with z hz
  rw [he]
  exact (hz.safe hm k).symm

variable {b π}

theorem SpinMoves.shift_reading (hm : MovingProbes m) (hc : h.FrozenMatch)
    (hu : b.SpinMoves π i X) :
    ∀ᵐ z ∂π.law, ∀ y : UnitTorus, b.terminalReading i X (y+x) z.2 =
      b.terminalReading i X y z.1 := by
  have hv := hu.current hm hc
  have ha := Room.moved_average π hv
  filter_upwards [hv] with z hz
  intro y
  let U (w : ℕ → Ω) := b.spinEarlier i X w - (∫ z, b.spinEarlier i X z ∂ν₀)
  have he : (s.flat_shot b.grid i).blockRow h (r₀) X
      (b.terminalValue i X (b.terminalWalk X i) ((level) i)) =
      b.spinEarlier i X := funext (b.full_row i X (s.flat_shot b.grid i))
  unfold terminalReading Shot.cellReading
  rw [he]
  exact b.probe_move i (b.grid.scale i) (D₀*Real.log A) (T:=U z.1) (U:=U z.2) (fun f => by
    simp only [U,ContinuousLinearMap.sub_apply,map_sub,hz,ha]) y

theorem SpinMoves.shift_scan (hm : MovingProbes m) (hc : h.FrozenMatch)
    (hs : b.ShiftSafe π) (hu : b.SpinMoves π i X) :
    ∀ᵐ z ∂π.law, ∀ y : UnitTorus, (b.terminalWalk X (i+1) i).read (y+x) z.2 =
      (b.terminalWalk X (i+1) i).read y z.1 := by
  have hv := b.terminal_row_formula X (Nat.lt_succ_self i)
  filter_upwards [hu.shift_reading hm hc,hs,π.left.quasiMeasurePreserving.ae hv,
    π.right.quasiMeasurePreserving.ae hv] with z hz hs' h₁ h₂
  intro y
  rw [h₂,h₁]
  by_cases hgood : z.1 ∈ b.good
  · rw [indicator_of_mem hgood,indicator_of_mem (hs'.mp hgood),hz]
  rw [indicator_of_not_mem (mt hs'.mpr hgood),indicator_of_not_mem hgood]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
