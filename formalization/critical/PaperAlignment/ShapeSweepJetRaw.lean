import PaperAlignment.ShapeSweepJetTape

/-! Transport on the original (unrecovered) Gaussian coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetRaw : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
open RealAxis (Controlled)
variable {y X Z σ l : ℝ} {f : Fourier → ℝ}

open Room Tangent.Cylindrical Channel
open scoped ScoreNoise
set_option synthInstance.maxHeartbeats 120000
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ]
attribute [local instance] Room.dual

theorem TapeReady.raw (r : TapeReady F) (h : (F.pinned r₀).Room w)
    (hl : A/2 ≤ -w.1) (p : (F.pinned r₀).Shot y)
    (d : h.RawMotion (F.grid.firstFace y) Γ I) :
    let U := d.response (F.grid.firstFace y)
    AEStronglyMeasurable U ((ν₀).restrict (h.safe (F.grid.firstFace y))) ∧
    p.Transport h U ∧ p.FixedTransport h U := by
  obtain ⟨e⟩ := d.swirls (by linarith only [r.length])
  exact ⟨d.strong p.bound,e.transports p (r.combined h hl _ (coord_le _))⟩


end ShapeGauges
end Critical.Shield.Method.Vary
end
