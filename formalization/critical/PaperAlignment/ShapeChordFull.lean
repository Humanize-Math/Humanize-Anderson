import PaperAlignment.ShapeChordBudget
import PaperAlignment.ShapeChordDynamics

/-! First resolved response, including every update before the first
macroscopic face. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
open Tangent Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Room Outer RollingNoise.Six Outer.Residual.Touch
open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P

variable {A y C R σ t : ℝ} {w : Input} {s : Gauge W φ m B A}
  {p : s.Shot y} {h : s.Room w} {ψ ρ : UnitTorusMollifier}
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (s.grid.firstFace y)
local notation "Op" => UnitTorusOperator

local notation "k₀" => s.grid.firstFace y

def shapeResponse (p : s.Shot y) (h : s.Room w)
    (ψ ρ : UnitTorusMollifier) (v : Input) (l : ℝ) :=
  p.terminal h v (fun z => h.velocity v z (h.shapeJet ψ ρ v l z) (s.grid.firstFace y))

theorem ShapeFlight.responses (r : p.ShapeFlight h ψ ρ C R σ t)
    (d : p.ChordZone h σ) (v : Input) (l : ℝ) :
    Start.Paired (ν₁) (E₀) (c₀) (p.shapeResponse h ψ ρ v l)
      (4*(graphPrice R*‖kinetic v.2.1‖ + (|(c₀).S*v.2.1.1| * (R*R)
        + |v.2.1.2.1| * Start.pairPrice R R + |l| * (Start.pairPrice R R*(h.data.g/t^2))
        + 1/A*chordCost (c₀).S h.data.g v l))) := by
  have hc := chordCost_kinetic (c₀).S h.data.g v l
  have hd := d.chord_test r.zones ((norm_nonneg _).trans hc) hc (r.budget v l)
  refine r.trial.paired v.2.1 (((r.test v l).add hd).congr ?_)
  exact .of_forall fun z => Or.inl (h.chord_split (k₀) v (h.shapeJet ψ ρ v l) z)

theorem ShapeFlight.response_bound (r : p.ShapeFlight h ψ ρ C R σ t)
    (d : p.ChordZone h σ) (v : Input) (l : ℝ) :
    Start.Paired (ν₁) (E₀) (c₀) (p.shapeResponse h ψ ρ v l)
      (4*((graphPrice R+1)*‖kinetic v.2.1‖ + (|(c₀).S*v.2.1.1| * (R*R+1)
        + |v.2.1.2.1| * (Start.pairPrice R R+1) + |l| * ((Start.pairPrice R R+1)*(h.data.g/t^2))))) := by
  refine (r.responses d v l).less ?_
  have h₀ : 1/A ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one r.length
  have hg := h.data.g_positive
  have h₁ := r.rate.trans (div_le_self hg.le (one_le_pow₀ (n:=2) r.unit))
  have hₐ := mul_le_mul_of_nonneg_right h₀ (norm_nonneg v.2.1.2.2)
  have hₘ := mul_le_mul_of_nonneg_right h₀ (abs_nonneg ((c₀).S*v.2.1.1))
  have hₗ := mul_le_mul_of_nonneg_right r.rate (abs_nonneg l)
  have hᵥ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (v.2.1.2.1/h.data.g))
  rw [abs_div,abs_of_pos hg,mul_div_cancel₀ _ hg.ne'] at hᵥ
  unfold chordCost
  rw [abs_div,abs_of_pos hg]
  rw [show kinetic v.2.1 = v.2.1.2.2 from rfl]
  linarith only [hₐ,hₘ,hₗ,hᵥ]

end Critical.Shield.Method.Vary.Gauge.Shot
end