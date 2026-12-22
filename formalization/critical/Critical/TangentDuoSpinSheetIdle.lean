import Critical.AnnulusFreeTerminalAxis
import Critical.TangentDuoSpinPaired


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spinSheetIdleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
local instance spinSheetIdleMaps : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spinSheetIdleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


private theorem flat_report_null (i : ℕ) (X : Column)
    (hv : forward (r₀) w.2.1.2.1 X = 0) (p : Atom) :
    ∀ᵐ z ∂ν₀, Reading.report (b.front i).positive (b.spinEarlier i X z) p = 0 := by
  let r := s.flat_shot b.grid i
  let U := b.terminalValue i X (b.terminalWalk X i) ((level) i)
  have h₀ : r.blockRow h (r₀) X U =ᵐ[ν₀] 0 := by
    filter_upwards [b.quiet_response hv i ((level) i)] with z hz
    have hzero : Shot.insertion (h.contact r.bound r.arc) z 0 = 0 := by
      ext1 f
      change kineticJet (0:State) (Shot.lift (h.contact r.bound r.arc) z f) = 0
      have hh := kineticJet_bound (0:State) (Shot.lift (h.contact r.bound r.arc) z f)
      have hv₀ : Trajectory.Body.kinetic (0:State) = 0 := rfl
      rw [hv₀,norm_zero,mul_zero,zero_mul] at hh
      exact norm_le_zero_iff.mp hh
    change r.blockRow h (r₀) X (b.terminalValue i X (b.terminalWalk X i) ((level) i)) z = 0
    rw [b.full_row i X r z,hv]
    simp [earlierMark,earlierJet,Room.correctedJet,Shot.sandwich,hzero,hz]
  filter_upwards [h₀] with z hz
  change r.blockRow h (r₀) X (b.terminalValue i X (b.terminalWalk X i) ((level) i)) z = 0 at hz
  rw [b.full_row i X r z] at hz
  change b.spinEarlier i X z = 0 at hz
  rw [hz]
  simp [Reading.report,physicalHeatSmoothedKernel]

private theorem cap_null_report {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} {D : ℝ} {n : ℕ}
    (hd : 0 ≤ D) (hf : ∀ᵐ z ∂μ, f z = 0) : Capped μ n f D := by
  refine ⟨0,(Bound.zero (H:=ℝ)).mono hd,?_⟩
  filter_upwards [hf] with z hz
  simp [hz]

theorem sheet_idle (hi : i < endIndex) (hv : forward (r₀) w.2.1.2.1 X = 0)
    (hh : 0 ≤ H) :
    b.SpinAxis hi X H ∧ b.SpinNear hi X H ∧ b.SpinPrecise hi X H := by
  have ha := s.pos
  let S := h.safe ((level) i)
  have he (t : UnitTorus) (u : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (p : Atom) :
      ∀ᵐ z ∂(Twin.law (ν₀) (b.spin_local_le hi t u)).restrict (S ×ˢ S),
        Reading.report (b.front i).positive (b.spinEarlier i X z.1) p -
          Reading.report (b.front i).positive (b.spinEarlier i X z.2) p = 0 := by
    have hz := b.flat_report_null i X hv p
    have h₁ := Twin.first (ν₀) (b.spin_local_le hi t u)
    have h₂ := Twin.second (ν₀) (b.spin_local_le hi t u)
    apply ae_restrict_of_ae
    filter_upwards [h₁.quasiMeasurePreserving.ae hz,h₂.quasiMeasurePreserving.ae hz] with z h₁ h₂
    exact sub_eq_zero.mpr (h₁.trans h₂.symm)
  refine ⟨?_,?_,?_⟩
  · intro p _ T F
    have hz : ∀ᵐ z ∂(ν₀).restrict T, F z = 0 := ae_restrict_of_ae (b.flat_report_null i X hv p)
    exact ⟨fun _ => ⟨cap_null_report (by positivity) hz,cap_null_report (by positivity) hz⟩,
      fun _ => ⟨cap_null_report (by positivity) hz,cap_null_report (by positivity) hz⟩⟩
  · intro t u _ p _ _
    exact cap_null_report (by positivity) (he t u p)
  · intro t u _ p _ _
    exact cap_null_report (by positivity) (he t u p)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
