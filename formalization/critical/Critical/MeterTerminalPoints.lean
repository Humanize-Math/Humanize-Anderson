import Critical.MeterPoint

/-! Local two-point estimates for actual motion suffice. All
measurability in operator norm for the deterministic parameter
variation is automatic. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Shot
variable (p : s.Shot y) (h : s.Room w)
  {v : Input} {U : (ℕ → Ω) → UnitTorusOperator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "ν₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "E₀" => h.safe (s.grid.firstFace y)

theorem terminal_meas (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    (hu : AEStronglyMeasurable U ((ν₀).restrict (E₀))) :
    AEStronglyMeasurable (p.terminal h v (p.shiftedJet h v U)) ((ν₀).restrict (E₀)) := by
  have hb : StronglyMeasurable (c₀).b.V := by
    have hh := s.potential_meas (s.grid.firstFace y) w
    rw [funext (h.potential (s.grid.firstFace y))] at hh
    exact hh
  have hg := green_meas (c₀) hb
  have hi := insertion_meas (c₀) hb v.2.1
  have hu' := (h.jet_meas hw p.bound v).add hu
  exact (hg.aestronglyMeasurable.mul
    (hi.aestronglyMeasurable.add (hu'.mul hg.aestronglyMeasurable))).const_smul
      ((-((c₀).base^2)⁻¹ : ℝ):ℂ)

def Points (v : Input) (U : (ℕ → Ω) → UnitTorusOperator) (D : ℝ) :=
  let T := p.terminal h v (p.shiftedJet h v U)
  AEStronglyMeasurable U ((ν₀).restrict (E₀)) ∧ ∀ᵐ x ∂ν₂,
    IntegrableOn (fun z => power (c₀) (T z) x) (E₀) ν₀ ∧
      (∫ z in (E₀), power (c₀) (T z) x ∂ν₀) ≤ D^2

theorem Points.oscillation {p : s.Shot y} {h : s.Room w} (he : p.Points h v U D)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) : p.Oscillation h v U D :=
  point_energy (h.contact p.bound p.arc) (p.terminal_meas h hw v he.1) he.2

end Shot
end Gauge
end Critical.Shield.Method.Vary
