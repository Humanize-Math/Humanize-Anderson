import Critical.TangentThermalArc
import Critical.TangentThermalJump
import Critical.TangentFlowSpacePairBoard
import Critical.TangentFlowSpaceActivation
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpacePairExerciseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- The adjoining cells are tested with a single Gaussian direction frozen
    at the start of the annulus. -/
def directChange {i : ℕ} (hi : i ≤ endIndex) (X : TangentV) {l : ℕ} (hj : l < s.grid.k)
    (g H c d' : ℝ) : Prop :=
  let v := forward (r₀) w.2.1.2.1 X
  let r := d.motion hi X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  let t := s.grid.logPoint (l+1)
  let U := (h₀).heatedForm hj.le (s.grid.arc_right l) v
  let V := (h₀).heatedForm hj (s.grid.arc_left (l+1)) v
  let U' := (h₀).adjustedForm (r.response l) a hj.le (s.grid.arc_right l) v
  let V' := (h₀).adjustedForm (r.response (l+1)) a hj (s.grid.arc_left (l+1)) v
  Openings W U' N θ c d' (radiusTime t) g H (Cubic.Warm.reach N) ∧
  Openings W V' N θ c d' (radiusTime t) g H (Cubic.Warm.reach N) ∧
  Openings W (rotatedSwitch Set.univ U V U' V') N θ c d' (radiusTime t)
    g H (insertionRate N*g^2)

theorem direct_switch {i l : ℕ} {hi : i ≤ endIndex} {hj : l < s.grid.k}
    {c F : ℝ} (hd : d.Parallel) (hx : Reachable q N B θ c F)
    (p : d.directChange hi X hj g H c F) (hg : 0 ≤ g) (hu : g ≤ 1) (hh : 0 ≤ H)
    (hn : 1 ≤ Cubic.allowanceScale N) :
    let v := forward (r₀) w.2.1.2.1 X
    (h₀).fullCost hj v g H (grading N) (Cubic.allowanceScale N) := by
  intro v
  let r := d.motion hi X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  obtain ⟨_,hk⟩ := d.accepted_slice hx hj.le (s.grid.arc_right l)
  obtain ⟨ha,hb,hc⟩ := p
  obtain ⟨he,hf⟩ := (hk.changed ha hb hc hg hu hh).costs hg hu hh hn
  have h₁ := (h₀).form_calibrated (r.response l) a d.room hj.le (s.grid.arc_right l) v
  have h₂ := (h₀).form_calibrated (r.response (l+1)) a d.room hj (s.grid.arc_left (l+1)) v
  obtain ⟨hp,hq⟩ := Cubic.Warm.simultaneous
    (by intro G D C hG hD; exact hd hi X hj hG hD) h₁ h₂ MeasurableSet.univ he
  exact ⟨hp,hq.trans_le hf⟩

/-- Use a single motion from the previous observation until the new interval closes.
    Gaussian compensation is simultaneous at both endpoints of every jump. -/
theorem lagged {u v : ℕ} (h : u < v) : u-1 ≤ v := (Nat.sub_le u 1).trans h.le

/-- Tests in the compensated frame. Both sides of an insertion use the very
same velocity. The exterior heat windows suffice for the mean estimate. -/
def RotatedMoments (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  let v := forward (r₀) w.2.1.2.1 X
  (∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      let U := (d.motion (lagged hj) X).response l
      let a := Shot.factor A (r₀) w.2.1.2.1 X
      Openings W ((h₀).adjustedForm U a h₁ hx v) N θ c d' (radiusTime b) g H (Cubic.Warm.reach N)) ∧
    ∀ l, ∀ hl : l ∈ Set.Ico (indices j) (indices (j+1)),
      let h₁ := hl.2.trans_le (s.scheduled d.fit d.small hj).bound
      d.directChange (lagged hj) X h₁ g H c d'


def Rotates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) : Prop :=
  ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M), d.SafeCost → A/2 ≤ -w.1 →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ (x : TangentV) {j : ℕ}, j ≤ Tangent.Radii.count N A θ →
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial a b p.g x
        d.VelocityCost X (d.request p z.size x X j) ∧ d.Travelled ∧ d.Parallel

theorem rotates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∀ᶠ N in atTop, Rotates W φ m B N := by
  filter_upwards [velocity_cost W φ m B hp,travelled W φ m B,parallel W φ m B]
    with N hc ht hd A θ M C s w d hs hl h hg hq a b ha hb x j hj
  exact ⟨hc d hs hl h hg hq ha hb x hj,ht d hl,hd d hl⟩

variable {d} {c F : ℝ} {i : ℕ}

theorem RotatedMoments.switches {hi : i < endIndex}
    (p : d.RotatedMoments X hi w.2.1.2.1 H c F)
    (hd : d.Travelled) (he':d.Parallel) (h : Regime C N θ) (hx : Reachable q N B θ c F) (hy : 4000257 ≤ Cubic.Warm.reach N)
    (hs : d.SafeCost) (hr : ReadySwitch s) (hm : MovingProbes m)
    (hg : 0 ≤ w.2.1.2.1) (hu : w.2.1.2.1 ≤ 1) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) :
    d.MixedMoments X i w.2.1.2.1 H := by
  have hn : 1 ≤ Cubic.allowanceScale N := by
    rw [reach_power (zero_lt_one.trans d.fit.positive)]
    exact one_le_pow₀ (by linarith only [hy])
  refine ⟨fun _ => grading N,d.total_duration hx h hi,?_,?_⟩
  · intro l hl u ht hq
    have hl' : l ≤ s.grid.k := hl.2.trans (s.scheduled d.fit d.small hi).bound
    have h₂ := p.1 l hl u ht hq
    obtain ⟨_,hk⟩ := d.accepted_slice hx hl' ht
    obtain ⟨p,hp,_⟩ := hd (lagged hi) X hl' ht
    exact (h₀).thermal_price d.room hm hl' ht (r₀) X hp
      (hk.valid h₂ hg hh) (zero_le_one.trans hn) hg hh
  intro l hl
  have h₃ := p.2 l hl
  have he := d.guard_slot hr hs hi hl.2 hh hv
  have hj := d.graded_jump hx
  have hl' : l < s.grid.k := hl.2.trans_le (s.scheduled d.fit d.small hi).bound
  have hc := d.direct_switch he' hx h₃ hg hu hh hn
  exact (h₀).thermal_jump d.room hl' he hj (cube_lower (h₀) hr.1) hu hh hn hc hg

variable (d)

theorem trial_rotated {c F a b : ℝ} (hd : Rotates W φ m B N) (_hu' : PulseRoom W φ m B N)
    (hl : A/2 ≤ -w.1)
    (_hp : ∀ {k}, k ≤ endIndex → (h₀).Activation (indices k) (Real.exp (-(1/50)*A)))
    (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (hx : InRange q N B θ c F)
    (hs : d.SafeCost) (hr : ReadySwitch s) (ha : |a| ≤ N)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2)
    (hm : MovingProbes m) (hu : w.2.1.2.1 ≤ 1) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ j, ∀ hj : j < p.J, let H := d.request p z.size x X j
        d.RotatedMoments X hj p.g H c F → d.MixedMoments X j p.g H := by
  intro z p x X i hi H hf
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)
  have hh : 0 ≤ H := request_pos (d:=d) p hz x X (Nat.le_of_lt hi)
  obtain ⟨_,ht,he⟩ := hd d hs hl h hg hq ha hb x (Nat.le_of_lt hi)
  have hv := d.trial_request h hg hq ha hb x (Nat.le_of_lt hi)
  exact hf.switches ht he h hx.1 hx.2 hs hr hm hg.le hu hh hv

end Board
end Gauge
end Critical.Shield.Method.Vary


