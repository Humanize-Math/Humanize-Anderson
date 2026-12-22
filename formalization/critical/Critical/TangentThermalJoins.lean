import Critical.TangentThermalSide
import Critical.TangentFlowPulseRounded

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalJoinsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator
/-- A single compensated derivative is tested at each time. This does
not presuppose any bound for a jump or any coupling of adjacent samples. -/
def SingleMoments (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  let v := forward (r₀) w.2.1.2.1 X
  ∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      let U := (d.motion (lagged hj) X).response l
      let a := Shot.factor A (r₀) w.2.1.2.1 X
      let Z := (h₀).adjustedForm U a h₁ hx v
      ∀ p : Ends, MarkedWindow W (Z (Cubic.Warm.sample p)).tangent p N θ c d' (radiusTime b)
        (Cubic.Warm.reach N*H/(radiusTime b)^3) (insertionRate N*g^2*H/(radiusTime b)^3)

variable {d} {c F γ D₁ : ℝ}

theorem single_to_direction {hj : j < endIndex} (hh : d.SingleMoments X hj w.2.1.2.1 H c F)
    (hs : d.SafeCost) (hp : w ∈ Plate β J A) (ha : d.Pulses)
    (hw : MarkedSchedule s N D₁ γ) (hsc : d.Scalable X H D₁)
    (ht : Regime C N θ) (hg : w.2.1.2.1 ≤ 1) (hH : 0 ≤ H) :
    d.DirectionMoments X hj w.2.1.2.1 H c F := by
  obtain ⟨hg',_,h₁,_⟩ := Room.unmarked_strength hp (d.fit.positive.le.trans d.fit.low)
  have hn := d.fit.positive
  have hm (t : ℝ) :
      insertionRate N*w.2.1.2.1^2*H/(radiusTime t)^3/2 ≤
        Cubic.Warm.reach N*H/(radiusTime t)^3 := by
    have hg₀ : insertionRate N*w.2.1.2.1^2 ≤ 1 :=
      mul_le_one₀ (inv_le_one_of_one_le₀ (one_le_pow₀ hn.le)) (sq_nonneg _)
        (pow_le_one₀ hg'.le hg)
    have h₀' : 1 ≤ Cubic.Warm.reach N :=
      Real.one_le_rpow hn.le (by norm_num)
    have ht' := Alarm.Mass.pos t
    refine (div_le_self (by unfold insertionRate; positivity) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hg₀.trans h₀') hH) (by positivity)
  have hn' := zero_le_one.trans hn.le
  constructor
  · intro l hl t hx h₂ h₁' U c' p
    exact (hh l hl t hx h₂ p).direction hn' (hm _)
  intro l hl
  have hl' : l < s.grid.k := hl.2.trans_le (s.scheduled d.fit d.small hj).bound
  let t := s.grid.logPoint (l+1)
  have ht' : t ∈ Set.Icc (rtime j) (rtime (j+1)) :=
    ⟨(s.scheduled d.fit d.small hj.le).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ hl.1)),
      (s.grid.logPoint_mono hl.2).trans (s.scheduled d.fit d.small hj).arc.1⟩
  have u := hh l ⟨hl.1,hl.2.le⟩ t (s.grid.arc_right l) ht'
  have v := hh (l+1) ⟨hl.1.trans (Nat.le_succ _),hl.2⟩ t (s.grid.arc_left (l+1)) ht'
  refine ⟨fun p => (u p).direction hn' (hm _),fun p => (v p).direction hn' (hm _),?_⟩
  intro p
  have hoff : (d.motion (lagged hj) X).off (l+1) := by
    refine (d.motion_off (lagged hj) X _).mpr ?_
    intro i hi
    exact Nat.lt_succ_of_le ((d.level_le hj.le (hi.le.trans (Nat.sub_le j 1)) ht).trans hl.1)
  obtain ⟨E,he,hb,hq⟩ := erased hw hs hj hl.2 ha p
  have hu : radiusTime t ≤ 1 := by
    have hr := Real.sqrt_pos.mpr (s.grid.pos (l+1))
    unfold t
    rw [radiusTime,Mesh.logPoint,
      min_eq_left hl',Real.exp_log hr,Real.sq_sqrt (s.grid.pos _).le]
    exact s.grid.unit _ hl'
  rw [rotatedSwitch_entire]
  exact (v p).sub (u p) he (hsc.quiet_price (lagged hj) hw.ready hw.small
    (hw.panel (h₀) hl') hoff p E hq)
    (hw.price h₁ measureReal_nonneg hb (Alarm.Mass.pos t) hu hH)

end Board
end Gauge
end Critical.Shield.Method.Vary

