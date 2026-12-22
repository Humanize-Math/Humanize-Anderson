import Critical.AnnulusBallRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallCurrentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {p o : ℕ}

def orbital (_s : Gauge W φ m B A) (o : ℕ) :=
  8*(β+q.setup.potential*A^o+1)+2*A^o

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem orbital_nn (s : Gauge W φ m B A) (o : ℕ) : 0 ≤ orbital s o := by
  have ha := s.pos
  have hb := q.beta
  have hc := q.setup.bound
  unfold orbital
  positivity

theorem packed_current {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    (hj : j ≤ endIndex) (X : TangentV) (hp : p ≠ 0)
    (hS : (d.site hj).S ≤ A^o*s.startTime) {D : ℝ} (hd : 0 ≤ D)
    (hb : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ D)
    (hT : Even.Capped μ p (fun z => (h₀).tangentJet (level s N θ j) z
      (forward (r₀) w.2.1.2.1 X)) (D/s.startTime))
    (hU : Even.Capped μ p (d.U hj X (level s N θ j)) (D/s.startTime)) :
    Even.Capped μ p (d.current hj hj X) ((4/β^2 / (d.site hj).S)*(orbital s o *D)) := by
  let a := d.site hj
  let V := forward (r₀) w.2.1.2.1 X
  have hu : a.S ≤ 1 := under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have hi := a.positive
  have h₁ := s.pos
  have h₂ := q.beta
  have h₃ := q.setup.bound
  have h₄ := s.startTime_pos
  let E := 8*(β+q.setup.potential*A^o+1)
  have he : 0 ≤ E*D := by unfold E; positivity
  have h₅ : 8*(β+q.setup.potential/s.startTime*a.S+1)*‖kinetic V.2.1‖ ≤ E*D := by
    refine mul_le_mul ?_ hb (norm_nonneg _) (by unfold E; positivity)
    have hh : q.setup.potential/s.startTime*a.S ≤ q.setup.potential*A^o :=
      (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ q.setup.potential/s.startTime)).trans_eq
        (by field_simp;ring)
    unfold E
    linarith only [hh]
  obtain ⟨Y,hY,hy⟩ := hT.sub hU hp
  have h₆ := (((Even.Bound.constant (le_of_eq (Real.norm_of_nonneg he))
    (μ:=ν₀)).mono_measure hμ).add (hY.scale a.S) hp).scale (4/β^2/a.S)
  rw [Real.norm_of_nonneg hi.le,Real.norm_of_nonneg (by positivity : 0 ≤ 4/β^2/a.S)] at h₆
  have h₇ : a.S*(D/s.startTime + D/s.startTime) ≤ 2*A^o*D := by
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_
    field_simp
    ring
  refine ⟨_,h₆.mono (mul_le_mul_of_nonneg_left (le_trans (add_le_add_left h₇ _)
    (le_of_eq ?_)) (by positivity)),?_⟩
  · unfold E orbital;ring
  filter_upwards [hy] with z hz
  change ‖d.current hj hj X z‖ ≤ (4/β^2/a.S)*(E*D+a.S*Y z)
  rw [d.current_eq hj hj X z]
  let r := s.scheduled d.fit d.small hj
  refine (Reading.short_sandwich a z hu ((h₀).bounded r.bound (restore W z))
    V.2.1 (d.force hj hj X z)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add h₅ (mul_le_mul_of_nonneg_left hz hi.le))
    (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary

