import Critical.TransitHeatEnergy
import Critical.TransitEndBlock

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} {p : s.Shot y} {r : s.Shot x} {h : s.Room w}
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open scoped ENNReal
open Tangent Tangent.Match
open Trajectory (direction)
open Lifts (MatrixData)
variable {a : ℝ} {X : Tangent.Match.Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}


variable {D R : ℝ} {v : Input}

theorem Points.window (he : p.Points h v U D) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (c : UnitTorus) (hR : 0 < R) :
    Cost ν (fun z => Backheat.localEnergy (warm_pos (a₀).positive)
      (p.terminal h v (p.shiftedJet h v U) z) c R) ((8*R)^4*D/(a₀).S^3) := by
  let T := p.terminal h v (p.shiftedJet h v U)
  have hc := Backheat.local_cost (a₀) (p.terminal_meas h hw v he.1) he.2 c hR
  have hp := (a₀).positive
  constructor
  · have hm := hc.1.const_mul ((a₀).S^6)⁻¹
    exact hm.congr (.of_forall fun _ => inv_mul_cancel_left₀ (by positivity) _)
  · have hm := hc.2
    rw [integral_const_mul] at hm
    rw [div_pow,← pow_mul,le_div_iff₀' (by positivity)]
    exact hm

end Gauge.Shot

open Lifts (MatrixData)
open Tangent Tangent.Match Trajectory
namespace Gauge.EndBlock
variable {A R a y : ℝ} {s : Gauge W φ m B A} {w : Input}
    {p : s.Shot y} {h : s.Room w} {X : Tangent.Match.Velocity MatrixData}
local notation "a₀" => h.contact p.bound p.arc
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The measured endpoint block also pays for every fixed observation window. -/
theorem window (b : EndBlock p h a) (J : ℕ) (e : Bounds)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1) (c : UnitTorus) (hR : 0 < R) :
    let v := direction (reverseVelocity a w.2.1.2.1 X)
    Shot.Cost ((ν₀).restrict (h.safe (s.grid.firstFace y)))
      (fun z => Shot.Backheat.localEnergy (Shot.warm_pos (a₀).positive)
        (p.terminal h v (p.shiftedJet h v (b.U X)) z) c R) ((8*R)^4*(b.close J e).D J X/(a₀).S^3) :=
  (b.points J e hw hx).window hw c hR

end Gauge.EndBlock
end Critical.Shield.Method.Vary
