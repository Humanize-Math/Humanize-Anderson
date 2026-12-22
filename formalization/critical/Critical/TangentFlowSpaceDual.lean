import Critical.TangentFlowSpaceSamples

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpaceDualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def DualMoments (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  let D := Cubic.allowanceScale N
  let v := forward (r₀) w.2.1.2.1 X
  (∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      (h₀).dualTests h₁ hx v g H (Cubic.Warm.reach N) ∧
      Openings W ((h₀).heatedForm h₁ hx v) N θ c d' (radiusTime b) g H (Cubic.Warm.reach N)) ∧
    ∀ l, ∀ hl : l ∈ Set.Ico (indices j) (indices (j+1)),
      let h₁ := hl.2.trans_le (s.scheduled d.fit d.small hj).bound
      let T := grading N*(D*g*H)/8000514
      d.ColumnInputs h₁ v T ∧ d.openedChange h₁ v g H c d'

variable {d} {c F : ℝ} {i : ℕ}

theorem dual_small (hn : 0 < N) (hy : 4000257 ≤ Cubic.Warm.reach N)
    (hg : 0 ≤ g) (hh : 0 ≤ H) :
    Cubic.Warm.reach N^2*g*H ≤ Cubic.allowanceScale N*g*H/4000257 := by
  have hr : 1 ≤ Cubic.Warm.reach N := by linarith only [hy]
  have hc : 4000257*Cubic.Warm.reach N^2 ≤ Cubic.allowanceScale N := by
    rw [reach_power hn]
    exact (mul_le_mul_of_nonneg_right hy (sq_nonneg _)).trans
      ((le_of_eq (pow_succ' _ 2).symm).trans (pow_le_pow_right₀ hr (by decide)))
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hg) hh]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem DualMoments.switches {hi : i < endIndex}
    (p : d.DualMoments X hi w.2.1.2.1 H c F)
    (h : Regime C N θ) (hx : Reachable q N B θ c F) (hy : 4000257 ≤ Cubic.Warm.reach N)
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
    obtain ⟨hk',hv',hd⟩ := (hk.valid h₂ hg hh).costs hg hh
    exact ⟨(h₀).washed_signal d.room hm hl' ht (r₀) X
      ((h₀).dualTest_cost d.room hl' ht _ h₁
        (dual_small (zero_lt_one.trans d.fit.positive) hy hg hh)) hv' hd
      (fun k => Cubic.warm_small (Alarm.Mass.pos _).le k),
      (h₀).form_cost d.room hl' ht (r₀) X (zero_le_one.trans hn) hg hh hk'⟩
  intro l hl
  obtain ⟨h₂,h₃,h₄,h₅⟩ := p.2 l hl
  have he := d.guard_slot hr hs hi hl.2 hh hv
  have hj := d.graded_jump hx
  have hl' : l < s.grid.k := hl.2.trans_le (s.scheduled d.fit d.small hi).bound
  obtain ⟨_,hk⟩ := d.accepted_slice hx hl'.le (s.grid.arc_right l)
  obtain ⟨hc,h₁⟩ := (hk.changed h₃ h₄ h₅ hg hu hh).costs hg hu hh hn
  refine ⟨(h₀).switch_mean d.room hl' he hj (cube_lower (h₀) hr.1) hu hh hn
    h₁ (d.diagonal_columns h₂),hj,?_⟩
  have hv := (h₀).signal_price d.room hl' (r₀) X ((Real.exp_pos _).le.trans hj) hg hh hc
  rw [show (h₀).localSignal l (r₀) X = d.switched X l by
    funext a b; exact (he.common a b).symm] at hv
  exact ⟨hv.pair₁,hv.pair₂,hv.term₁,hv.term₂,hv.term₃⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
