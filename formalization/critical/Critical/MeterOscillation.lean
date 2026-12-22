import Critical.MeterCancellation

/-! The terminal fluctuation budget controls the physical signed
velocity. The additional noise direction may be any admissible
motion, in particular the averaged annular construction. -/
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
  {v : Input} {U : (ℕ → Ω) → UnitTorusOperator} {X : (ℕ → Ω) → ℝ} {Y D : ℝ}

theorem drift_integrable (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) :
    IntegrableOn (p.drift h v s.surface) (h.safe (s.grid.firstFace y)) ν₀ := by
  obtain ⟨_,_,hs⟩ := p.secants hw v
  have he := h.safe_meas p.bound
  have hd : ∀ᵐ z ∂(ν₀).restrict (h.safe (s.grid.firstFace y)), h.good (s.grid.firstFace y) z :=
    (ae_restrict_mem he).mono fun _ hz => h.safe_good hz
  exact (hs.slope (p.regular hw (path_differential v hw s.surface_coupled p.bound hd))).1

def shiftedJet (_p : s.Shot y) (h : s.Room w) (v : Input) (U : (ℕ → Ω) → UnitTorusOperator) (z : ℕ → Ω) :=
  h.jet v s.surface (s.grid.firstFace y) z + U z

def Oscillation (v : Input) (U : (ℕ → Ω) → UnitTorusOperator) (D : ℝ) :=
  let E := h.safe (s.grid.firstFace y)
  let W := p.square h v (p.shiftedJet h v U)
  IntegrableOn W E ν₀ ∧ (∫ z in E, W z ∂ν₀) ≤ D^2

theorem signed_shift (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hx : (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(Y+2)*A))
    (hi : Integrable X ν₀) (hz : (∫ z, X z ∂ν₀) = 0)
    (hq : Integrable (fun z => X z^2) ν₀)
    (hp : (∫ z, X z^2 ∂ν₀) ≤ Real.exp (Y*A))
    (he : ∀ᵐ z ∂(ν₀).restrict (h.safe (s.grid.firstFace y)),
      p.drift h v s.surface z + X z = p.differential w v (p.shiftedJet h v U) z)
    (hd : 0 ≤ D) (hs : p.Oscillation h v U D) :
    |p.signed h v| ≤ D * (1+8/β)^2 / RealAxis.HeatSymbol.time (-y)^3 + Real.exp (-A) := by
  refine signed_cancellation (h.safe_meas p.bound) hx hi hz hq hp
    (p.drift_integrable h hw v) hs.1 (RealAxis.HeatSymbol.time_pos _) (sq_nonneg _) hd ?_ hs.2
  filter_upwards [he] with z hz
  rw [hz]
  exact p.square_bound h v _ z

variable {H Γ I : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
    {L : (ℕ → Ω) → H →L[ℝ] UnitTorusOperator}

theorem signed_motion (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hx : (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(Y+2)*A))
    (b : Motion (ℕ → Ω) Γ I H)
    (hu : b.Usable ν₀ ρ (p.sample w) (p.gradient w L))
    (hi : Integrable (fun z => (p.gradient w L z (b.average ρ z))^2) ν₀)
    (hq : (∫ z, (p.gradient w L z (b.average ρ z))^2 ∂ν₀) ≤ Real.exp (Y*A))
    (hd : 0 ≤ D) (hs : p.Oscillation h v (fun z => L z (b.average ρ z)) D) :
    |p.signed h v| ≤ D * (1+8/β)^2 / RealAxis.HeatSymbol.time (-y)^3 + Real.exp (-A) := by
  obtain ⟨hl,he⟩ := b.admissible hu
  exact p.signed_shift h hw hx hl he hi hq (.of_forall fun z =>
    p.combine w v (h.jet v s.surface (s.grid.firstFace y)) L (b.average ρ) z) hd hs

end Shot
end Gauge
end Critical.Shield.Method.Vary
