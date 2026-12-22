import PaperAlignment.CrudeCost
import Critical.AnnulusEvenCore

/-! The length threshold is common to the radii, tangents and motions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeCompleteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem lower_order {E : Type*} [NormedAddCommGroup E]
    {F : (ℕ → Ω) → E} (h : Capped ν₀ (2*p) F H) : Capped ν₀ p F H := by
  obtain ⟨Y,hY,he⟩ := h
  exact ⟨Y,hY.limit (by omega),he⟩

theorem AllRadii.lower_order {d : Board s w N θ M} (h : d.AllRadii X (2*p) H) :
    d.AllRadii X p H := by
  intro k hk j hj t ht
  exact ⟨Board.lower_order (h hk hj ht).1,fun x => Board.lower_order ((h hk hj ht).2 x)⟩

/-- Uniform in the continuum of observation radii and in the choice of
the prefix of motions. A positive integer p may be fixed beforehand.
The two inequalities define the normalization of the input direction. -/
theorem paper_crude (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
        d.Higher X (2*p) H c ∧ d.AllRadii X (2*p) (Real.exp ((c+4)*A)*H) ∧
          d.AllRadii X p (Real.exp ((c+4)*A)*H) := by
  obtain ⟨c,hc,he⟩ := high_moments W φ m B family.profiles hp
  refine ⟨c,hc,?_⟩
  filter_upwards [he,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Room.crudeReserve q B)),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*crudeRowRate β))] with N h hr hl
  intro A θ M s w d ha hw X H hf hs
  have hh := h d ha hw X hf hs
  have hu := Real.exp_le_exp.mpr d.fit.low
  have h₀' : d.AllRadii X (2*p) (Real.exp ((c+4)*A)*H) := d.all_radii hh (by omega) (hr.trans hu) (hl.trans hu)
  exact ⟨hh,h₀',h₀'.lower_order⟩

#print axioms paper_crude
end Board
end Gauge
end Critical.Shield.Method.Vary
