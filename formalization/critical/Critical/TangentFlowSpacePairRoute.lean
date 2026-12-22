import Critical.TangentFlowSpacePairMark

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpacePairRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def TiltedPrice {i : ℕ} (hi : i ≤ endIndex) (X : TangentV) {l : ℕ} (hj : l < s.grid.k)
    (T : ℝ) : Prop :=
  let r := d.motion hi X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  let t := radiusTime (s.grid.logPoint (l+1))
  ∀ k, Tangent.Even.Capped ν₀ 1
    ((h₀).rotatedBand (r.response l) (r.response (l+1)) a hj (r₀) X k k).tangent
    (T/t*Cubic.spread t k k)

def PairedMoments (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  let D := Cubic.allowanceScale N
  let v := forward (r₀) w.2.1.2.1 X
  (∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      let U := (d.motion hj.le X).response l
      let a := Shot.factor A (r₀) w.2.1.2.1 X
      (h₀).translatedTests U a h₁ hx v g H (Cubic.Warm.reach N) ∧
      Openings W ((h₀).adjustedForm U a h₁ hx v) N θ c d' (radiusTime b) g H (Cubic.Warm.reach N)) ∧
    ∀ l, ∀ hl : l ∈ Set.Ico (indices j) (indices (j+1)),
      let h₁ := hl.2.trans_le (s.scheduled d.fit d.small hj).bound
      let T := grading N*(D*g*H)/8000514
      d.TiltedPrice hj.le X h₁ T ∧ d.adjustedChange hj.le X h₁ g H c d'

variable {d} {c F : ℝ} {i : ℕ}

theorem PairedMoments.switches {hi : i < endIndex}
    (p : d.PairedMoments X hi w.2.1.2.1 H c F)
    (hd : d.Travelled) (he':d.Parallel) (h : Regime C N θ) (hx : Reachable q N B θ c F) (hy : 4000257 ≤ Cubic.Warm.reach N)
    (hs : d.SafeCost) (hr : ReadySwitch s) (hm : MovingProbes m)
    (hg : 0 ≤ w.2.1.2.1) (hu : w.2.1.2.1 ≤ 1) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) :
    d.SwitchMoments X i w.2.1.2.1 H := by
  have hn : 1 ≤ Cubic.allowanceScale N := by
    rw [reach_power (zero_lt_one.trans d.fit.positive)]
    exact one_le_pow₀ (by linarith only [hy])
  refine ⟨fun _ => grading N,d.total_duration hx h hi,?_,?_⟩
  · intro l hl u ht hq
    have hl' : l ≤ s.grid.k := hl.2.trans (s.scheduled d.fit d.small hi).bound
    obtain ⟨h₁,h₂⟩ := p.1 l hl u ht hq
    obtain ⟨_,hk⟩ := d.accepted_slice hx hl' ht
    obtain ⟨p,hp,_⟩ := hd hi.le X hl' ht
    exact (h₀).calibrated_price d.room hm hl' ht (r₀) X hp
      ((d.motion hi.le X).symmetric hl') h₁
      (dual_small (zero_lt_one.trans d.fit.positive) hy hg hh)
      (hk.valid h₂ hg hh) (zero_le_one.trans hn) hg hh
  intro l hl
  obtain ⟨h₂,h₃⟩ := p.2 l hl
  have he := d.guard_slot hr hs hi hl.2 hh hv
  have hj := d.graded_jump hx
  have hl' : l < s.grid.k := hl.2.trans_le (s.scheduled d.fit d.small hi).bound
  obtain ⟨hc,h₁⟩ := d.adjusted_switch he' hx h₃ hg hu hh hn
  refine ⟨(h₀).switch_mean d.room hl' he hj (cube_lower (h₀) hr.1) hu hh hn
    h₁ ?_,hj,?_⟩
  · intro k
    rw [((h₀).rotated_read _ _ (Shot.factor A (r₀) w.2.1.2.1 X) d.room hl'
      (he' hi.le X hl') (r₀) X k k).2]
    exact (h₂ k).mean (by decide)
  have hv := (h₀).signal_price d.room hl' (r₀) X ((Real.exp_pos _).le.trans hj) hg hh hc
  rw [show (h₀).localSignal l (r₀) X = d.switched X l by
    funext a b; exact (he.common a b).symm] at hv
  exact ⟨hv.pair₁,hv.pair₂,hv.term₁,hv.term₂,hv.term₃⟩

variable (d)

theorem trial_paired {c F a b : ℝ} (hd : d.Travelled) (he':d.Parallel) (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (hx : InRange q N B θ c F)
    (hs : d.SafeCost) (hr : ReadySwitch s) (ha : |a| ≤ N)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2)
    (hm : MovingProbes m) (hu : w.2.1.2.1 ≤ 1) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ j, ∀ hj : j < p.J, let H := d.request p z.size x X j
        d.PairedMoments X hj p.g H c F → d.SwitchMoments X j p.g H := by
  intro z p x X i hi H hf
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)
  have hh : 0 ≤ H := request_pos (d:=d) p hz x X (Nat.le_of_lt hi)
  have ht := d.trial_request h hg hq ha hb x (Nat.le_of_lt hi)
  exact hf.switches hd he' h hx.1 hx.2 hs hr hm hg.le hu hh ht

end Board
end Gauge
end Critical.Shield.Method.Vary
