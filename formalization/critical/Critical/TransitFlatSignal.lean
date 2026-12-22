import Critical.TransitFlatBill
import Critical.AnnulusPointMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatProjectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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


variable {h : s.Room w} {Γ I : Type} [MeasurableSpace Γ]


variable [StandardBorelSpace Ω] [Nonempty Ω]



namespace FlatTape
local notation "Column" => Tangent.Match.Velocity MatrixData
variable (d : FlatTape h Γ I)

open TwoLoop.Return.Difference

def signal (i : ℕ) := (d.shot i).pairedSymbol h d.around d.start

theorem signal_mass (i : ℕ) (X : Column) :
    (d.rows d.bill).m i X = Real.exp (d.atTime i)^2 * d.signal i X 0 := by
  change (d.shot i).massRow h d.around d.start X = _
  rw [Shot.massRow_eq,signal,Shot.symbol_zero]
  change Real.exp (- -d.atTime i)^2 * _ = _
  rw [neg_neg]

theorem signal_matrix (i : ℕ) (X : Column) :
    (d.rows d.bill).z i X = Tangent.Match.project (d.signal i X) := by
  rw [signal,Shot.symbol_project]
  rfl

theorem signal_fourth (i : ℕ) (X : Column) :
    (d.rows d.bill).F i X = Fourth.limit (Real.exp (d.atTime i)^2) (d.signal i X) :=
  d.fourth i X

theorem signal_valid (X : Column) (i : ℕ) (hi : i ≤ d.plan.J) :
    Fourth.Estimate (d.signal i X) (Real.exp (d.atTime i)^2 * (d.rows d.bill).F i X) := by
  have hh : d.atTime i ≤ -β*A := (d.ordered (mem_Iic.mpr hi) (mem_Iic.mpr le_rfl) hi).trans_eq d.last
  have he : d.atTime i ≤ 0 := hh.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) s.pos.le)
  have hu : (h.contact (d.shot i).bound (d.shot i).arc).S ≤ 1 := under he
  rw [d.signal_fourth,Fourth.limit,mul_div_cancel₀ _ (sq_pos_of_pos (Real.exp_pos _)).ne']
  exact (d.shot i).paired_estimate h d.around d.start X hu

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
