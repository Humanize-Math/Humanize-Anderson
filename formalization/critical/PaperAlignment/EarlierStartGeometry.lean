import PaperAlignment.EarlierBare
import PaperAlignment.CrudeSeparationCost
import Critical.SpatialRestartRelayLenses
import Critical.TangentSlotNearEarlyReach
import Critical.AnnulusBallTangent
import Critical.AnnulusBallCurrent
import Critical.AnnulusBallBound
import Critical.AnnulusBallSeed

/-! The heat columns and the reach of the differentiated physical potential in the whole initial range. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)




open Shot Rings
local notation "r" => Real.exp y
local notation "j₀" => s.grid.firstFace y
local notation "H₀" => UnitTorusL2
local notation "a₀" => d.point e
variable {u H : ℝ} {a : PulseInitial q}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include e in
theorem earlier_start_reach (hj : (j₀) < s.grid.k) :
    Real.sqrt (s.grid.t (j₀+1)) ≤ 2*r := by
  have he := (s.grid.onArc hj.le e.arc).before
  change s.grid.t (j₀) ≤ RealAxis.HeatSymbol.time (-y) at he
  rw [RealAxis.HeatSymbol.time,neg_neg] at he
  have h := (s.grid.step (j₀) hj).2
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h.trans ((mul_le_mul
    (by linarith only [q.setup.step,q.setup.small] : 1+q.setup.g ≤ 4) he
    (s.grid.pos _).le (by norm_num)).trans_eq (by ring))⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_start_potential (hS : (a₀).S ≤ A^i*s.startTime)
    (hL : q.setup.potential*A^i ≤ L) (z : ℕ → Ω) :
    ‖(a₀).b.V z‖ ≤ L/(a₀).S := by
  have ha := s.pos
  have hb := q.setup.bound
  have ht := s.startTime_pos
  rw [le_div_iff₀ (a₀).positive]
  exact ((mul_le_mul ((h₀).bounded e.bound (restore W z)) hS (a₀).positive.le
    (by positivity)).trans_eq (by field_simp; ring : q.setup.potential/s.startTime *
      (A^i*s.startTime) = q.setup.potential*A^i)).trans hL

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_start_leg (a : PulseInitial q) (hs : Alarm.Thermal.Slender y)
    (hS : (a₀).S ≤ A^i*s.startTime) (hL : q.setup.potential*A^i ≤ L)
    (hc : a.C ≤ L) (hL' : 1 ≤ L) (h₁ : 0 < u) (h₂ : a.C ≤ u) :
    ∀ z x, EarlyLeg (a₀) z (normalPulse (a₀) x) x (initialRadius (u*r))
      (12*L^2) (Real.exp (-(a.γ*u))) := by
  have hh := a.leg (h₀) e.bound e.arc hs (show 0 < u*r by positivity) hL' hc
    (by rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']; exact h₂)
    (d.earlier_start_potential e hS hL)
  have he : initialError a.γ (u*r) y = Real.exp (-(a.γ*u)) := by
    rw [initialError,mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  rw [←he]
  exact hh.1

end Board
end Gauge
end Critical.Shield.Method.Vary