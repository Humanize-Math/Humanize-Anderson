import Critical.TransitFilteredTests

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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






variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ


open TwoLoop.Return.Difference

variable {d} in
theorem FilteredTrials.route {h : Regime C N θ} {hg : 0 < w.2.1.2.1}
    {hq : w.2.1.2.1^2*N ≤ 64} {a b : ℝ} (p : d.FilteredTrials h hg hq a b)
    (hs : d.SafeCost) (hr : ReadySwitch s) (ha : |a| ≤ N)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2)
    (hm : MovingProbes m) (hu : w.2.1.2.1 ≤ 1) (hn : 1 ≤ Cubic.allowanceScale N) :
    d.RouteTrials h hg hq a b := by
  intro x X i hi H
  obtain ⟨⟨K,hK,hf,hc⟩,hp⟩ := p x i hi
  refine ⟨⟨K,hK,?_,?_⟩,hp⟩
  · intro l hl u hx hy
    have hl' : l ≤ s.grid.k := hl.2.trans (s.scheduled d.fit d.small hi).bound
    obtain ⟨h₁,h₂⟩ := hf l hl u hx hy
    let z := h.geometry d.fit hg hq
    have hz : 0 ≤ z.size :=
      mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)
    have hh : 0 ≤ H := request_pos (d:=d) (z.budget h.ready) hz x X (Nat.le_of_lt hi)
    exact ⟨(h₀).source_force d.room hm hl' hx (r₀) X
      ((h₀).kernel_supply d.room hl' hx (r₀) X h₁)
      (fun k => Cubic.warm_small (Alarm.Mass.pos _).le k),
      (h₀).form_cost d.room hl' hx (r₀) X (zero_le_one.trans hn) hg.le hh h₂⟩
  intro l hl
  obtain ⟨hj,h₁,h₂,h₃⟩ := hc l hl
  let z := h.geometry d.fit hg hq
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)
  have hh : 0 ≤ H := request_pos (d:=d) (z.budget h.ready) hz x X (Nat.le_of_lt hi)
  have ht := d.trial_request h hg hq ha hb x (Nat.le_of_lt hi)
  have he := d.guard_slot hr hs hi hl.2 hh ht
  have hl' : l < s.grid.k := hl.2.trans_le (s.scheduled d.fit d.small hi).bound
  refine ⟨(h₀).switch_mean d.room hl' he hj (cube_lower (h₀) hr.1) hu hh hn
    h₁ (d.diagonal_columns h₂),hj,?_⟩
  have hv := (h₀).signal_price d.room hl' (r₀) X ((Real.exp_pos _).le.trans hj) hg.le hh h₃
  rw [show (h₀).localSignal l (r₀) X = d.switched X l by
    funext a b; exact (he.common a b).symm] at hv
  exact ⟨hv.pair₁,hv.pair₂,hv.term₁,hv.term₂,hv.term₃⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
