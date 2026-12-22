import Critical.AnnulusPointActive
import Critical.AnnulusEvenTiny

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenEdgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 185000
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


open Shot.Backheat

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem edge_square (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ A in atTop, ∀ {m : Method q.setup} {s : Gauge W φ m B A} {w : Input}
      {N θ M : ℝ} (d : Board s w N θ M) {j : ℕ} (hj : j ≤ Tangent.Radii.count N A θ),
      level s N θ j < s.grid.k → ∀ (z : ℕ → Ω) (x : UnitTorus),
      Edge (d.site hj) z x (A^2*Real.sqrt (d.site hj).S) (Real.exp (-(ξ*A^2))) := by
  obtain ⟨C,c,hC,hc,h⟩ := edge_constants (W:=W) (φ:=φ) (B:=B) q
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (Real.log (C/(10*q.setup.δ))/(c/2)),
    eventually_ge_atTop (100*Real.log (2*Real.pi))] with A ha hb hp
  intro m s w N θ M d j hj hu z x
  let a := d.site hj
  let p := s.scheduled d.fit d.small hj
  have hr : 2*Real.pi*Real.sqrt a.S ≤ 1 := by
    have hl := d.radius_upper hj
    have he : Real.sqrt a.S = Tangent.Radii.radius N A θ j :=
      (congrArg Real.sqrt (d.site_time hj)).trans (Real.sqrt_sq (d.fit.pos hj).le)
    rw [he,←Real.log_le_log_iff (mul_pos (by positivity) (d.fit.pos hj)) zero_lt_one,
      Real.log_mul (by positivity) (d.fit.pos hj).ne',Real.log_one]
    linarith only [hp,hl]
  let R := A^2*Real.sqrt a.S
  have ht := h (d.room.self_of_nhds) hu p.arc hr z x R
  obtain ⟨u,hs,hh⟩ := ht
  refine ⟨u,hs,hh.trans (mul_le_mul_of_nonneg_left ?_ a.positive.le)⟩
  apply (Real.sqrt_le_iff).mpr
  refine ⟨(Real.exp_pos _).le,?_⟩
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hz : R / Real.sqrt a.S = A^2 := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr a.positive).ne'
  change C * Real.exp (-c*(R/Real.sqrt a.S))/(10*q.setup.δ) ≤ _
  rw [hz,mul_div_right_comm,←Real.exp_log (div_pos hC hd),←Real.exp_add,
    sq (Real.exp _),←Real.exp_add,Real.exp_le_exp]
  have hi := mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by decide : 2 ≠ 0)) hc.le
  linarith only [hi,(div_le_iff₀ (half_pos hc)).mp hb]

end Board
end Gauge
end Critical.Shield.Method.Vary
