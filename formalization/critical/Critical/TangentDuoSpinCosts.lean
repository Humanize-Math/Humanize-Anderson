import Critical.TangentDuoSpinMaterial
import Critical.AnnulusFreePointReadings
import Critical.AnnulusFreeCoordinate
import Critical.SpatialRestartOrbitTerminalWide

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinCostsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinCostsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinCostsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i



theorem spinTotal_step (hi : i < endIndex) (X : Column) (t : UnitTorus) :
    b.turnStep i X t =ᵐ[ν₀] b.spinTotal hi X t := by
  filter_upwards [b.spin_whirl hi X t] with z hz
  unfold spinTotal turnStep
  rw [whirl_scale, hz]

theorem spinRead_mem (_hi : i < endIndex) (hm : MovingProbes m)
    {Y : ℝ} (hh : b.SpinSharp i X Y) :
    MemLp (b.spinRead i X) 128 ((ν₀).restrict (h.safe ((level) (i+1)))) := by
  let S := h.safe ((level) (i+1))
  let μ := (ν₀).restrict S
  letI : IsFiniteMeasure μ := by unfold μ; infer_instance
  have he := b.spin_read_on hm i X
  have hf := (b.spin_operator_tail hh).mono_measure (Measure.restrict_le_self (s:=S))
  have hg : Capped μ 256 (fun z => b.spinRead i X z - b.spinShift i X)
      ((4/β^2 / (b.front i).S)*(9*Y)) := by
    refine hf.major ?_
    filter_upwards [he] with z hz
    rw [hz]
  have hb := hg.bound ((b.spinRead_strong i X).aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hc := hb.mem.add (memLp_const (b.spinShift i X))
  have hd : MemLp (b.spinRead i X) ((256:ℕ) : ℝ≥0∞) μ := by
    simpa only [Pi.add_def,sub_add_cancel] using hc
  exact hd.mono_exponent (by norm_num)

theorem spinTotal_regular (hi : i < endIndex) [NeZero (b.grid.cells ⟨i,hi⟩)]
    (t : UnitTorus) (hp : b.SpinSupply hi X H t) (ha : annularGain A 128 ≤ Real.exp (13*A)) :
    StronglyMeasurable (fun z => b.turnTest i z (b.spinTotal hi X t z)) ∧
      MemLp (fun z => b.turnTest i z (b.spinTotal hi X t z)) 128 (ν₀) := by
  obtain ⟨L,hL⟩ := (b.turnTest_regular i).2
  have hm := b.turnStep_256 i X t ha le_rfl
  have ht : MemLp (b.spinTotal hi X t) 128 (ν₀) :=
    (hm.mem.ae_eq (b.spinTotal_step hi X t)).mono_exponent (by norm_num)
  have hh : StronglyMeasurable (fun z => b.turnTest i z (b.spinTotal hi X t z)) :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      ((b.turnTest_meas i).prodMk (b.spinTotal_meas hi t hp))
  exact ⟨hh,ht.of_le_mul (c:=L) hh.aestronglyMeasurable (.of_forall fun z =>
    (b.turnTest i z).le_of_opNorm_le (hL z) _)⟩

def SpinPoints (hi : i < endIndex) (X : Column) (g H : ℝ) : Prop :=
  ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    let v := b.turnView hi hl hu
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ E : Set (ℕ → Ω), MeasurableSet E → (∀ᵐ z ∂ν₀, z ∈ E) →
      PointReadings (OffBall.regions W) E t (D₀*Real.log A) (c₁)
        ((load₀).D i X + Board.reserve A H/2) g
        ((Board.reserve A H/2)/(2+4*v.envelope)) (K₀) H v
        (fun j z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z)
        (fun j z => Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hi X t j z)
        (b.spinBasis hi t) (b.spinRate hi t) (b.spinRead i X) (b.turnTest i)
        (h.safe ((level) (i+1))) (b.spinBackground i)
        (b.spinDirection i X) (b.spinTotal hi X t)

theorem spin_material (hi : i < endIndex) (hm : MovingProbes m)
    (hD : 0 < D₀) (hq : Shortage A θ D₀)
    {Y : ℝ} (hh : b.SpinSharp i X Y) (ha : annularGain A 128 ≤ Real.exp (13*A))
    (ht : letI := b.turn_pos hi; ∀ t, b.SpinSupply hi X H t)
    (hr : b.SpinPoints hi X g H) : b.SpinMaterial hi X g H := by
  intro hl hu
  letI := b.turn_pos hi
  filter_upwards [hr hl hu] with t hx
  intro E hE he
  have h₀ := b.spinTotal_regular hi t (ht t) ha
  exact (hx E hE he).checked (mul_pos hD (zero_lt_one.trans_le hq.scale))
    (b.spinRead_strong i X) h₀.1 (b.spinRead_mem hi hm hh) h₀.2

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
