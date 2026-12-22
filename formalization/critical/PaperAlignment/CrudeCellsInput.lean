import PaperAlignment.CrudeMotions
import Critical.AnnulusFreeCrudeCells

/-! Simultaneous estimates on the actual physical path. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeCellsInputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


def MotionCells (d : Board s w N θ M) (X : TangentV) (p : ℕ) (H : ℝ) : Prop :=
  ∀ {i} (hi : i < endIndex), ∀ {r : ℝ} (b : Seed.Cover r) (j : Fin b.n),
    Bound ν₀ p (fun z => Room.crudeCell b j (∫ t, d.stepDirection hi X z t)) H

theorem motion_cells (hp : 0 < p) (X : TangentV)
    (hg : annularGain A p ≤ Real.exp (13*A)) (ha : 1 ≤ A)
    (hs : scaling w A (r₀) X ≤ Real.exp (13*A)*H) :
    d.MotionCells X (2*p) (Real.exp (37*A)*H) := by
  intro i hi r b u
  have hh := d.stepDirection_bound hp hi X hg ha hs
  exact hh.major ((Room.crudeCell b u).continuous.comp_aestronglyMeasurable hh.measured)
    (.of_forall fun _ => Room.crudeCell_norm b u _)

theorem paper_crude_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
        d.AllRadii X (2*p) (Real.exp (c*A)*H) ∧ d.AllRadii X p (Real.exp (c*A)*H) ∧
        d.MotionCells X (2*p) (Real.exp (c*A)*H) ∧ d.MotionCells X p (Real.exp (c*A)*H) := by
  obtain ⟨c,hc,he⟩ := paper_crude W φ m B family hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 (annularGain_large p)
  refine ⟨max (c+4) 37,lt_max_of_lt_right (by norm_num),?_⟩
  filter_upwards [he,eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with N h ht hN
  intro A θ M s w d ha hw X H hf hs
  have hh : d.AllRadii X (2*p) (Real.exp ((c+4)*A)*H) := (h d ha hw X hf hs).2.1
  have hm : d.MotionCells X (2*p) (Real.exp (37*A)*H) := d.motion_cells hp X (hT A (ht.trans d.fit.low)) (hN.trans d.fit.low) hs
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc' {b : ℝ} (h : b ≤ max (c+4) 37) :
      Real.exp (b*A)*H ≤ Real.exp (max (c+4) 37*A)*H :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h s.pos.le)) hy
  have h₁ : d.AllRadii X (2*p) (Real.exp (max (c+4) 37*A)*H) := by
    intro k hk j hj t ht
    exact ⟨(hh hk hj ht).1.mono (hc' (le_max_left _ _)),
      fun x => ((hh hk hj ht).2 x).mono (hc' (le_max_left _ _))⟩
  have h₂ : d.MotionCells X (2*p) (Real.exp (max (c+4) 37*A)*H) := by
    intro i hi r b u
    exact (hm hi b u).mono (hc' (le_max_right _ _))
  refine ⟨h₁,h₁.lower_order,h₂,?_⟩
  intro i hi r b u
  exact (h₂ hi b u).limit (by omega)

#print axioms paper_crude_moments
end Board
end Gauge
end Critical.Shield.Method.Vary
