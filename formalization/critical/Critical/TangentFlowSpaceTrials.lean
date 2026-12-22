import Critical.TangentFlowSpaceRange

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpaceTrialsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def openedChange {l : ℕ} (hj : l < s.grid.k) (v : Input) (g H c d' : ℝ) : Prop :=
  let t := s.grid.logPoint (l+1)
  let U := (h₀).heatedForm hj.le (show t ∈ s.grid.arc l from
    ⟨s.grid.logPoint_mono (Nat.le_succ l),le_rfl⟩) v
  let V := (h₀).heatedForm hj (show t ∈ s.grid.arc (l+1) from
    ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩) v
  Openings W U N θ c d' (radiusTime t) g H (Cubic.Warm.reach N) ∧
  Openings W V N θ c d' (radiusTime t) g H (Cubic.Warm.reach N) ∧
  Openings W (Cubic.Warm.switch ((h₀).safe (l+1)) U V) N θ c d' (radiusTime t)
    g H (insertionRate N*g^2)

def OpenMoments (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  let D := Cubic.allowanceScale N
  let v := forward (r₀) w.2.1.2.1 X
  (∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      (h₀).responseSize h₁ hx v (D*g*H/4000257) ∧
      Openings W ((h₀).heatedForm h₁ hx v) N θ c d' (radiusTime b) g H (Cubic.Warm.reach N)) ∧
    ∀ l, ∀ hl : l ∈ Set.Ico (indices j) (indices (j+1)),
      let h₁ := hl.2.trans_le (s.scheduled d.fit d.small hj).bound
      let T := grading N*(D*g*H)/8000514
      d.ColumnInputs h₁ v T ∧ d.openedChange h₁ v g H c d'

def OpenPasses (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (a b c d' : ℝ) : Prop :=
  let z := h.geometry d.fit hg hq
  let p := z.budget h.ready
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    ∀ j, ∀ hj : j < p.J, let H := d.request p z.size x X j
      d.OpenMoments X hj p.g H c d' ∧ d.PointPass X j p.g H C



variable {d} {a b c d' : ℝ} {h : Regime C N θ} {hg : 0 < w.2.1.2.1}
    {hq : w.2.1.2.1^2*N ≤ 64}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem OpenMoments.spatial {j : ℕ} {hj : j < endIndex}
    (p : d.OpenMoments X hj g H c d') (h : Regime C N θ)
    (hu : Reachable q N B θ c d') (hg : 0 ≤ g) (ht : g ≤ 1) (hh : 0 ≤ H) :
    d.SpatialMoments X hj g H := by
  refine ⟨fun _ => grading N,d.total_duration hu h hj,?_,?_⟩
  · intro l hl u hx hy
    obtain ⟨h₁,h₂⟩ := p.1 l hl u hx hy
    obtain ⟨_,hk⟩ := d.accepted_slice hu (hl.2.trans (s.scheduled d.fit d.small hj).bound) hx
    exact ⟨h₁,hk.valid h₂ hg hh⟩
  intro l hl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.2 l hl
  have he : l < s.grid.k := hl.2.trans_le (s.scheduled d.fit d.small hj).bound
  obtain ⟨_,hk⟩ := d.accepted_slice hu he.le (s.grid.arc_right l)
  exact ⟨d.graded_jump hu,h₁,hk.changed h₂ h₃ h₄ hg ht hh⟩

theorem OpenPasses.spatial (p : d.OpenPasses h hg hq a b c d')
    (hu : Reachable q N B θ c d') (ht : w.2.1.2.1 ≤ 1) :
    d.SpatialPasses h hg hq a b := by
  intro x X i hi H
  obtain ⟨hm,hp⟩ := p x i hi
  let z := h.geometry d.fit hg hq
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)
  have hh : 0 ≤ H := request_pos (d:=d) (z.budget h.ready) hz x X (Nat.le_of_lt hi)
  exact ⟨hm.spatial h hu hg.le ht hh,hp⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
