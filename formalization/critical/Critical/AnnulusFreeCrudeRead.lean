import Critical.AnnulusFreeClippedCube
import Critical.AnnulusFreeHigher
import Critical.TangentDuoSpinPrice
import Critical.AnnulusFreeBinding
import Critical.TangentDuoSize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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


open Channel Local Lattice FreeSum Even Metric Shot Room
open Tangent.Radii
open Lifts (MatrixData)
local notation "Atom" => UnitTorus × UnitTorus
local notation "Column" => Tangent.Match.Velocity MatrixData
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {θ H D₀ κ δ : ℝ} {E : Set (ℕ → Ω)}

namespace Board
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ
local notation "h₀" => d.room.self_of_nhds
local notation "k₀" => level s N θ i
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)


local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "ord" => Tangent.Radii.order N A θ j
variable {X : Column}

def CrudeRead (i : ℕ) (X : Column) (H : ℝ) : Prop :=
  ∀ j < i, ∀ t, Bound ν₀ 128 ((d.walk X i j).read t)
    (cellPrice N M * (2*d.physicalReadings.D j X + reserve N H) /
      Shot.factor A (r₀) w.2.1.2.1 X)

theorem crude_read (hi : i ≤ endIndex) (hm : d.Retention) (hs : d.SafeCost)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hh : 0 ≤ H) : d.CrudeRead i X H := by
  intro j hj x
  have hj' := hj.trans_le hi
  letI := d.slice_pos hj'
  let u : FreeSum.Cell (Tangent.Radii.order N A θ j) := 0
  let t := x - unitScreeningGridCentre _ u
  have ht : tile t u = x := by unfold tile t; exact sub_add_cancel _ _
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  have ha : 0 < a := Shot.factor_pos _ _ _ _
  have hx := ((d.live_uncut hj' t u hm hs hhi hf hn hh).mono_measure
    (Measure.restrict_mono (d.safe j hj') le_rfl)).indicator d.measured
  have hme : Measurable ((d.walk X i j).read x) :=
    (d.walk X i j).measured.comp (measurable_const.prodMk measurable_id)
  refine (hx.weighted (by positivity : 0 ≤ a⁻¹) hme.aestronglyMeasurable ?_).mono ?_
  · filter_upwards [d.row_formula hi X hj] with z hz
    rw [hz x,Real.norm_eq_abs]
    by_cases h : z ∈ d.good
    · rw [indicator_of_mem h,indicator_of_mem h,d.fullRead_good hj' X t u h,ht]
      refine (Shot.trim_self _ _).trans ?_
      rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),inv_mul_eq_div,Real.norm_eq_abs]
    rw [indicator_of_not_mem h,abs_zero]
    positivity
  rw [inv_mul_eq_div]
  unfold a
  exact le_of_eq (by ring)

end Board

namespace FlatBoard
variable {h : s.Room w} (b : FlatBoard h θ D₀) {X : Column}
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "lev" => fun j => s.grid.firstFace (b.grid.atTime j)

def CrudeRead (i : ℕ) (X : Column) (H : ℝ) : Prop :=
  ∀ j < i, ∀ t, Bound ν₀ 128 ((b.terminalWalk X i j).read t)
    (cellPrice A D₀ * (2*b.terminalRows.D j X + Board.reserve A H) /
      Shot.factor A (r₀) w.2.1.2.1 X)

theorem crude_read (hi : i ≤ b.grid.part.count) (hn : 64 ≤ A)
    (hs : ∀ j, b.EarlierSize j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X)
      H (2*historyExponent m+60))
    (hH : 0 ≤ H) (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : ∀ k ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe k)ᶜ ≤ Real.exp (-(crudePrice m + 2)*A)) :
    b.CrudeRead i X H := by
  intro j hj x
  have he : (lev) j ≤ s.grid.firstFace (-β*A) := by
    rw [← b.grid.last]
    exact b.terminal_levels (hj.le.trans hi)
  rw [b.terminal_kept X hj,← b.terminal_kept X (Nat.lt_succ_self j)]
  exact b.spin_unscaled x (b.spin_reading j hn (hs j) hH hc hr (hu _ he) x)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
