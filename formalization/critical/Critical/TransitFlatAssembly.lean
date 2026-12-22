import Critical.TangentFlatGeometry
import Critical.PivotSchedule
import Critical.TransitFlatEntry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatAssemblyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℝ}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent Tangent.Match
open Lifts (MatrixData)
variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {Γ I : Type} [MeasurableSpace Γ] {h : s.Room w} {U Y : ℝ} {e : State}
local notation "Column" => Tangent.Match.Velocity MatrixData


open Tangent.Radii

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem flat_shot (s : Gauge W φ m B A) (p : FlatGrid A β θ) (i : ℕ) :
    s.Shot (p.atTime i) := by
  obtain ⟨hl,hu⟩ := p.interval i
  have hi : s.grid.logPoint 0 ≤ firstTime A θ := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    refine Real.log_le_log (Real.sqrt_pos.mpr (s.grid.pos 0)) (s.initial_radius.trans ?_)
    refine le_trans ?_ (p.fit.brackets (Nat.zero_le _)).1
    rw [p.fit.time_zero]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [Real.log_pos p.fit.positive])) (by norm_num)
  have he : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have hy := s.grid.first_spec (hi.trans hl) (hu.trans_eq he.symm)
  exact ⟨hy.1,hy.2⟩

namespace FlatTape

variable (p : FlatGrid A β θ) (r : Regime C A θ)
    (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*A ≤ 64) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (d : ∀ i, Column → h.GridMotion (s.grid.firstFace (p.atTime i)) Γ I)
    (hd : ∀ i X, ∃ M : ℝ, 0 ≤ M ∧ ∀ l t x, |(d i X).measures.G l t x| ≤ M)

def assemble : FlatTape h Γ I where
  plan := (p.geometry r hg hq).budget r.ready
  coupling := rfl
  large := p.fit.positive.le
  start := Tangent.Radii.radius A A θ 0
  length := (Real.le_log_iff_exp_le (p.fit.pos (Nat.zero_le _))).mp p.fit.first_interval.1
  atTime := p.atTime
  first := p.first
  last := p.last
  ordered := p.ordered.monotoneOn _
  shot := s.flat_shot p
  around := hw
  motion := d
  bound := hd

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem assembled_times (Y : ℝ)
    (hy : Y = -Critical.Budget.a * Seed.View.midway β A ∨ Y = -β*(2*A)) :
    ∃ i ≤ (assemble p r hg hq hw d hd).plan.J, (assemble p r hg hq hw d hd).atTime i = Y :=
  p.hits Y hy

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
