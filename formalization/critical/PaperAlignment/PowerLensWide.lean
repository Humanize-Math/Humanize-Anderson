import PaperAlignment.PowerLensGlobal
import PaperAlignment.PowerLensRelay
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensWideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot Even.Pieces
variable {δ : ℝ} (hδ : 0 < δ)

theorem jump_short_global_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) (hs : δ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ H →
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ),
      ∀ {t : ℝ} (e : s.Shot t) (u : PT),
      Bound ν₀ 256 (d.shortRowEntry hδ hk X e.bound e.arc u)
        (Real.exp ((historyExponent m+56)*A)*H) := by
  filter_upwards [charged_moment W φ m B hh,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Room.crudeReserve q B)),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*shortRate δ β))] with N h hr hl
  intro A θ M s w d ha hw X H hv k hk t e u
  have hp := s.pos
  have hf := hv.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hv)
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 13*A)))
  have hh := h d ha hw X hf
  have hu := Real.exp_le_exp.mpr d.fit.low
  rw [show historyExponent m+56 = historyExponent m+52+4 by ring]
  exact d.short_row_all hδ hs hh (by decide) (hr.trans hu) (hl.trans hu) hk e.bound e.arc u

/-- This covers the exponentially unlikely errors of the global cutoff,
for every test short enough to lie inside the unsmoothed radius. -/
theorem jump_short_exceptional (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) (hs : δ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ H →
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ),
      ∀ {t : ℝ} (e : s.Shot t) (u : PT) (Q : Set (ℕ → Ω)),
      MeasurableSet Q →
      (ν₀).real Q ≤ Real.exp (-256*((historyExponent m+60)*A)) →
      Bound ν₀ 128 (Q.indicator (d.shortRowEntry hδ hk X e.bound e.arc u))
        (Real.exp (-4*A)*H) := by
  filter_upwards [jump_short_global_moments hδ W φ m B hh hs] with N hf
  intro A θ M s w d ha hw X H hv k hk t e u Q hQ he
  refine (((hf d ha hw X hv hk e u).short Q he).indicator hQ).mono (le_of_eq ?_)
  rw [mul_right_comm,←Real.exp_add]
  ring_nf

theorem T_crude_short_bound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hs : δ ≤ 1) {r : ℝ} (hp : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ),
      ∀ {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j) (x : PT),
      BoundUpTo ν₀ (2*r) (d.shortRowEntry hδ hk X hj ht x) (Real.exp (c*A)*H) := by
  obtain ⟨c,hc,he⟩ := paper_crude W φ m B family (Nat.ceil_pos.mpr hp)
  refine ⟨c+4,by positivity,?_⟩
  filter_upwards [he,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Room.crudeReserve q B)),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*shortRate δ β))] with N h hr hl
  intro A θ M s w d ha hw X H hf k hk j hj t ht x
  have hh : d.Higher X (2*⌈r⌉₊) H c := by
    by_cases hn : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
    · exact d.inert hn (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _))
    exact (h d ha hw X hf ((balancing_norm s.pos.le hn).trans hf)).1
  have hu := Real.exp_le_exp.mpr d.fit.low
  have h₁ := Nat.ceil_pos.mpr hp
  refine (d.short_row_all hδ hs hh (by omega) (hr.trans hu) (hl.trans hu) hk hj ht x).up_to ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil r) (by norm_num)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
